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
def q11EdgeS001G036082P08U : Rat := ((22491570443391113231 : Rat) / 19598645412518845000)
def q11EdgeS001G036082P08LogArgument : Rat := ((512773637158268371425120257225463259361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082P08AtanArgument : Rat := ((22491570443391113231 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082P08U_exact : q11EdgeS001G036082X - pinnedEdge 8 = q11EdgeS001G036082P08U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (40 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (22491570443391113231 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 8) = N3.frac (22491570443391113231) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P08U = N3.frac (22491570443391113231) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22491570443391113231 : Int) * 19598645412518845000 = (22491570443391113231 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 8) = q11EdgeS001G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P08LogArgument_exact : q11EdgeS001G036082P08U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P08LogArgument := by
  have hBridge1 : q11EdgeS001G036082P08U = N3.frac (22491570443391113231) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22491570443391113231 : Int) * (22491570443391113231 : Int) * (384106902005645968101847480134025000000 : Int) = (505870741010024717821604632225463259361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082P08U * q11EdgeS001G036082P08U) = N3.frac (505870741010024717821604632225463259361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08U ^ 2) = (q11EdgeS001G036082P08U * q11EdgeS001G036082P08U) := pow_two q11EdgeS001G036082P08U
  have hBridge8 : (q11EdgeS001G036082P08U ^ 2) = N3.frac (505870741010024717821604632225463259361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((505870741010024717821604632225463259361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P08U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P08LogArgument = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 = (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P08U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P08AtanArgument_exact : q11EdgeS001G036082P08U / q11EdgeS001G036082Y = q11EdgeS001G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P08U = N3.frac (22491570443391113231) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22491570443391113231 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (22491570443391113231 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P08U / q11EdgeS001G036082Y) = N3.frac (22491570443391113231) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P08AtanArgument = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22491570443391113231 : Int) * 2627336321875000000 = (22491570443391113231 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082P08U / q11EdgeS001G036082Y) = q11EdgeS001G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P08LogK : Int := 1
def q11EdgeS001G036082P08LogDown : Rat := ((366955509995 : Rat) / 549755813888)
def q11EdgeS001G036082P08LogUp : Rat := ((733911019991 : Rat) / 1099511627776)
def q11EdgeS001G036082P08LogY : Rat := ((-182800303893 : Rat) / 916711323883)
theorem q11EdgeS001G036082P08LogK_exact : logRed q11EdgeS001G036082P08LogArgument = q11EdgeS001G036082P08LogK := by
  have hBridge1 : q11EdgeS001G036082P08LogArgument = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (74044801791165647147109745448309054241 : Int) * 512773637158268371425120257225463259361 + (-98848060602048178118853750573596615648 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P08LogArgument.num = (512773637158268371425120257225463259361 : Int) ∧ q11EdgeS001G036082P08LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (74044801791165647147109745448309054241) (-98848060602048178118853750573596615648) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 512773637158268371425120257225463259361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (512773637158268371425120257225463259361 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 512773637158268371425120257225463259361 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512773637158268371425120257225463259361 : Int) * 1 * (384106902005645968101847480134025000000 : Int) = (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P08LogArgument / pow2z (0 : Int)) = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt41 : (4 : Int) * 384106902005645968101847480134025000000 < (512773637158268371425120257225463259361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893303452221241867970851140289778082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (128 : Int) - 128 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 512773637158268371425120257225463259361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G036082P08LogDown_exact : rdn (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK) = q11EdgeS001G036082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogArgument = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (768213804011291936203694960268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512773637158268371425120257225463259361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK) = N3.frac (512773637158268371425120257225463259361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (768213804011291936203694960268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733911019990 : Int) * 768213804011291936203694960268050000000 ≤ (512773637158268371425120257225463259361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182437626174762221373834427376079611136 rfl
  have hInt18 : (512773637158268371425120257225463259361 : Int) * 1099511627776 < ((733911019990 : Int)+1) * 768213804011291936203694960268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585776177836529714829860532891970388863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK)) = N3.frac (733911019990) 1099511627776 := root129_rdn_cert (733911019990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P08LogDown = N3.frac (366955509995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733911019990 : Int) * 549755813888 = (366955509995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK)) = q11EdgeS001G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P08LogUp_exact : rup (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK) = q11EdgeS001G036082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogArgument = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (768213804011291936203694960268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (512773637158268371425120257225463259361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (512773637158268371425120257225463259361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK) = N3.frac (512773637158268371425120257225463259361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (768213804011291936203694960268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733911019991 : Int)-1) * 768213804011291936203694960268050000000 < (512773637158268371425120257225463259361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182437626174762221373834427376079611135 rfl
  have hInt18 : (512773637158268371425120257225463259361 : Int) * 1099511627776 ≤ (733911019991 : Int) * 768213804011291936203694960268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585776177836529714829860532891970388864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK)) = N3.frac (733911019991) 1099511627776 := root129_rup_cert (733911019991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P08LogUp = N3.frac (733911019991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733911019991 : Int) * 1099511627776 = (733911019991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P08LogArgument / pow2z q11EdgeS001G036082P08LogK)) = q11EdgeS001G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P08LogY_exact : logCoordinate q11EdgeS001G036082P08LogDown = q11EdgeS001G036082P08LogY := by
  have hBridge1 : q11EdgeS001G036082P08LogDown = N3.frac (366955509995) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366955509995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182800303893 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P08LogDown - (1 : Rat)) = N3.frac (-182800303893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366955509995 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916711323883 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P08LogDown + (1 : Rat)) = N3.frac (916711323883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182800303893 : Int) * 549755813888 * (916711323883 : Int) = (-182800303893 : Int) * 549755813888 * (916711323883 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P08LogDown - (1 : Rat)) / (q11EdgeS001G036082P08LogDown + (1 : Rat))) = N3.frac (-182800303893) (916711323883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P08LogDown = ((q11EdgeS001G036082P08LogDown - (1 : Rat)) / (q11EdgeS001G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P08LogDown = N3.frac (-182800303893) (916711323883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt23 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182800303893 : Int) * 916711323883 = (-182800303893 : Int) * 916711323883 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P08LogDown = q11EdgeS001G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P08LogH0 : Rat := ((163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428 : Rat) / 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865)
def q11EdgeS001G036082P08LogH1 : Rat := ((196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761 : Rat) / 576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355)
def q11EdgeS001G036082P08LogH2 : Rat := ((47036218133145554582042333064929810186636460953427878446283670076288416608 : Rat) / 228484269841835874041050355086837445007524612872134383107977269093854601065)
def q11EdgeS001G036082P08LogH3 : Rat := ((8016316283412196812673668928247085512665438257671 : Rat) / 54377734456616712933198928033488192580740988435517)
def q11EdgeS001G036082P08LogH4 : Rat := ((9544699724618906146773620 : Rat) / 83195605482196930093571211)
def q11EdgeS001G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P08LogP1 : Rat := ((33415951103373150955449 : Rat) / 840359651335322526197689)
def q11EdgeS001G036082P08LogP2 : Rat := ((1116625788143025304771782272456046501582791601 : Rat) / 706204343592424843288297766668677825723908940721)
def q11EdgeS001G036082P08LogP3 : Rat := ((37313112737352840734470111538494448587446350433177878479689802383849 : Rat) / 593465635952820452054676246978798558461102890576972423657083815828193769)
def q11EdgeS001G036082P08LogP4 : Rat := ((1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201 : Rat) / 498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841)
def q11EdgeS001G036082P08LogP5 : Rat := ((41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249 : Rat) / 419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449)
def q11EdgeS001G036082P08LogP6 : Rat := ((1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801 : Rat) / 352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361)
theorem q11EdgeS001G036082P08LogH6_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 6 0 = q11EdgeS001G036082P08LogH6 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P08LogH5_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 5 1 = q11EdgeS001G036082P08LogH5 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840359651335322526197689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH6)) = q11EdgeS001G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 5 0 q11EdgeS001G036082P08LogH6 q11EdgeS001G036082P08LogH5 q11EdgeS001G036082P08LogH6_exact hBridge32
theorem q11EdgeS001G036082P08LogH4_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 4 2 = q11EdgeS001G036082P08LogH4 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH4 = N3.frac (9544699724618906146773620) (83195605482196930093571211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9243956164688547788174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (1 : Int) * (9243956164688547788174579 : Int) = (33415951103373150955449 : Int) * 840359651335322526197689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH5) = N3.frac (33415951103373150955449) (9243956164688547788174579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9243956164688547788174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83195605482196930093571211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9243956164688547788174579 + (33415951103373150955449 : Int) * 9) * (83195605482196930093571211 : Int) = (9544699724618906146773620 : Int) * 9 * 9243956164688547788174579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH5)) = N3.frac (9544699724618906146773620) (83195605482196930093571211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83195605482196930093571211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83195605482196930093571211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9544699724618906146773620 : Int) * 83195605482196930093571211 = (9544699724618906146773620 : Int) * 83195605482196930093571211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH5)) = q11EdgeS001G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 4 1 q11EdgeS001G036082P08LogH5 q11EdgeS001G036082P08LogH4 q11EdgeS001G036082P08LogH5_exact hBridge32
theorem q11EdgeS001G036082P08LogH3_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 3 3 = q11EdgeS001G036082P08LogH3 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH3 = N3.frac (8016316283412196812673668928247085512665438257671) (54377734456616712933198928033488192580740988435517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH4 = N3.frac (9544699724618906146773620) (83195605482196930093571211) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83195605482196930093571211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7768247779516673276171275433355456082962998347931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (9544699724618906146773620 : Int) * (7768247779516673276171275433355456082962998347931 : Int) = (35438357699360505214627642127375632814634272820 : Int) * 840359651335322526197689 * 83195605482196930093571211 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH4) = N3.frac (35438357699360505214627642127375632814634272820) (7768247779516673276171275433355456082962998347931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7768247779516673276171275433355456082962998347931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54377734456616712933198928033488192580740988435517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7768247779516673276171275433355456082962998347931 + (35438357699360505214627642127375632814634272820 : Int) * 7) * (54377734456616712933198928033488192580740988435517 : Int) = (8016316283412196812673668928247085512665438257671 : Int) * 7 * 7768247779516673276171275433355456082962998347931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH4)) = N3.frac (8016316283412196812673668928247085512665438257671) (54377734456616712933198928033488192580740988435517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54377734456616712933198928033488192580740988435517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54377734456616712933198928033488192580740988435517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8016316283412196812673668928247085512665438257671 : Int) * 54377734456616712933198928033488192580740988435517 = (8016316283412196812673668928247085512665438257671 : Int) * 54377734456616712933198928033488192580740988435517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH4)) = q11EdgeS001G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 3 2 q11EdgeS001G036082P08LogH4 q11EdgeS001G036082P08LogH3 q11EdgeS001G036082P08LogH4_exact hBridge32
theorem q11EdgeS001G036082P08LogH2_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 2 4 = q11EdgeS001G036082P08LogH2 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH2 = N3.frac (47036218133145554582042333064929810186636460953427878446283670076288416608) (228484269841835874041050355086837445007524612872134383107977269093854601065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH3 = N3.frac (8016316283412196812673668928247085512665438257671) (54377734456616712933198928033488192580740988435517) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54377734456616712933198928033488192580740988435517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45696853968367174808210071017367489001504922574426876621595453818770920213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (8016316283412196812673668928247085512665438257671 : Int) * (45696853968367174808210071017367489001504922574426876621595453818770920213 : Int) = (267872832955675954766452409512464237026307675800200364937643251503499279 : Int) * 840359651335322526197689 * 54377734456616712933198928033488192580740988435517 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH3) = N3.frac (267872832955675954766452409512464237026307675800200364937643251503499279) (45696853968367174808210071017367489001504922574426876621595453818770920213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45696853968367174808210071017367489001504922574426876621595453818770920213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228484269841835874041050355086837445007524612872134383107977269093854601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45696853968367174808210071017367489001504922574426876621595453818770920213 + (267872832955675954766452409512464237026307675800200364937643251503499279 : Int) * 5) * (228484269841835874041050355086837445007524612872134383107977269093854601065 : Int) = (47036218133145554582042333064929810186636460953427878446283670076288416608 : Int) * 5 * 45696853968367174808210071017367489001504922574426876621595453818770920213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH3)) = N3.frac (47036218133145554582042333064929810186636460953427878446283670076288416608) (228484269841835874041050355086837445007524612872134383107977269093854601065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228484269841835874041050355086837445007524612872134383107977269093854601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228484269841835874041050355086837445007524612872134383107977269093854601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47036218133145554582042333064929810186636460953427878446283670076288416608 : Int) * 228484269841835874041050355086837445007524612872134383107977269093854601065 = (47036218133145554582042333064929810186636460953427878446283670076288416608 : Int) * 228484269841835874041050355086837445007524612872134383107977269093854601065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH3)) = q11EdgeS001G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 2 3 q11EdgeS001G036082P08LogH3 q11EdgeS001G036082P08LogH2 q11EdgeS001G036082P08LogH3_exact hBridge32
theorem q11EdgeS001G036082P08LogH1_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 1 5 = q11EdgeS001G036082P08LogH1 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH1 = N3.frac (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761) (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH2 = N3.frac (47036218133145554582042333064929810186636460953427878446283670076288416608) (228484269841835874041050355086837445007524612872134383107977269093854601065) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228484269841835874041050355086837445007524612872134383107977269093854601065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (47036218133145554582042333064929810186636460953427878446283670076288416608 : Int) * (192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785 : Int) = (1571759965224785405232435046361810737764658926481980354814434325670581794210474432000966559696992 : Int) * 840359651335322526197689 * 228484269841835874041050355086837445007524612872134383107977269093854601065 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH2) = N3.frac (1571759965224785405232435046361810737764658926481980354814434325670581794210474432000966559696992) (192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785 + (1571759965224785405232435046361810737764658926481980354814434325670581794210474432000966559696992 : Int) * 3) * (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 : Int) = (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761 : Int) * 3 * 192008961339890942868215888655826314844471561105208007675268822720942781481093602570733112419938785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH2)) = N3.frac (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761) (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761 : Int) * 576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 = (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761 : Int) * 576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH2)) = q11EdgeS001G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 1 4 q11EdgeS001G036082P08LogH2 q11EdgeS001G036082P08LogH1 q11EdgeS001G036082P08LogH2_exact hBridge32
theorem q11EdgeS001G036082P08LogH0_exact : hsum (q11EdgeS001G036082P08LogY ^ 2) 0 6 = q11EdgeS001G036082P08LogH0 := by
  have hBridge1 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt2 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge6 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge8 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P08LogH0 = N3.frac (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428) (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P08LogH1 = N3.frac (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761) (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355) := rfl
  have hInt19 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33415951103373150955449 : Int) * (196724241235565299083913193794911747057765537884653948739712125697954526863725025866736012099029761 : Int) * (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) = (2191242541991944725776214911126708534190981915653776476739590964648664155303045975494804835110593223193195120774345372563 : Int) * 840359651335322526197689 * 576026884019672828604647665967478944533414683315624023025806468162828344443280807712199337259816355 := rfl
  have hBridge23 : ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH1) = N3.frac (2191242541991944725776214911126708534190981915653776476739590964648664155303045975494804835110593223193195120774345372563) (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 + (2191242541991944725776214911126708534190981915653776476739590964648664155303045975494804835110593223193195120774345372563 : Int) * 1) * (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) = (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428 : Int) * 1 * 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH1)) = N3.frac (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428) (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428 : Int) * 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 = (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428 : Int) * 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P08LogY ^ 2) * q11EdgeS001G036082P08LogH1)) = q11EdgeS001G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 0 5 q11EdgeS001G036082P08LogH1 q11EdgeS001G036082P08LogH0 q11EdgeS001G036082P08LogH1_exact hBridge32
theorem q11EdgeS001G036082P08LogP0_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P08LogP0 := by
  have hBridge1 : q11EdgeS001G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P08LogP1_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P08LogP1 := by
  have hBridge1 : q11EdgeS001G036082P08LogP1 = N3.frac (33415951103373150955449) (840359651335322526197689) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33415951103373150955449 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 1 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP0 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33415951103373150955449 : Int) * 840359651335322526197689 = (33415951103373150955449 : Int) * 840359651335322526197689 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP0 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 0 q11EdgeS001G036082P08LogP0 q11EdgeS001G036082P08LogP1 q11EdgeS001G036082P08LogP0_exact hBridge19
theorem q11EdgeS001G036082P08LogP2_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P08LogP2 := by
  have hBridge1 : q11EdgeS001G036082P08LogP2 = N3.frac (1116625788143025304771782272456046501582791601) (706204343592424843288297766668677825723908940721) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP1 = N3.frac (33415951103373150955449) (840359651335322526197689) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706204343592424843288297766668677825723908940721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33415951103373150955449 : Int) * (33415951103373150955449 : Int) * (706204343592424843288297766668677825723908940721 : Int) = (1116625788143025304771782272456046501582791601 : Int) * 840359651335322526197689 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP1 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (1116625788143025304771782272456046501582791601) (706204343592424843288297766668677825723908940721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706204343592424843288297766668677825723908940721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706204343592424843288297766668677825723908940721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1116625788143025304771782272456046501582791601 : Int) * 706204343592424843288297766668677825723908940721 = (1116625788143025304771782272456046501582791601 : Int) * 706204343592424843288297766668677825723908940721 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP1 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 1 q11EdgeS001G036082P08LogP1 q11EdgeS001G036082P08LogP2 q11EdgeS001G036082P08LogP1_exact hBridge19
theorem q11EdgeS001G036082P08LogP3_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P08LogP3 := by
  have hBridge1 : q11EdgeS001G036082P08LogP3 = N3.frac (37313112737352840734470111538494448587446350433177878479689802383849) (593465635952820452054676246978798558461102890576972423657083815828193769) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP2 = N3.frac (1116625788143025304771782272456046501582791601) (706204343592424843288297766668677825723908940721) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (706204343592424843288297766668677825723908940721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593465635952820452054676246978798558461102890576972423657083815828193769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1116625788143025304771782272456046501582791601 : Int) * (33415951103373150955449 : Int) * (593465635952820452054676246978798558461102890576972423657083815828193769 : Int) = (37313112737352840734470111538494448587446350433177878479689802383849 : Int) * 706204343592424843288297766668677825723908940721 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP2 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (37313112737352840734470111538494448587446350433177878479689802383849) (593465635952820452054676246978798558461102890576972423657083815828193769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593465635952820452054676246978798558461102890576972423657083815828193769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593465635952820452054676246978798558461102890576972423657083815828193769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37313112737352840734470111538494448587446350433177878479689802383849 : Int) * 593465635952820452054676246978798558461102890576972423657083815828193769 = (37313112737352840734470111538494448587446350433177878479689802383849 : Int) * 593465635952820452054676246978798558461102890576972423657083815828193769 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP2 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 2 q11EdgeS001G036082P08LogP2 q11EdgeS001G036082P08LogP3 q11EdgeS001G036082P08LogP2_exact hBridge19
theorem q11EdgeS001G036082P08LogP4_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P08LogP4 := by
  have hBridge1 : q11EdgeS001G036082P08LogP4 = N3.frac (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201) (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP3 = N3.frac (37313112737352840734470111538494448587446350433177878479689802383849) (593465635952820452054676246978798558461102890576972423657083815828193769) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (593465635952820452054676246978798558461102890576972423657083815828193769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37313112737352840734470111538494448587446350433177878479689802383849 : Int) * (33415951103373150955449 : Int) * (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 : Int) = (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201 : Int) * 593465635952820452054676246978798558461102890576972423657083815828193769 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP3 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201) (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201 : Int) * 498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 = (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201 : Int) * 498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP3 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 3 q11EdgeS001G036082P08LogP3 q11EdgeS001G036082P08LogP4 q11EdgeS001G036082P08LogP3_exact hBridge19
theorem q11EdgeS001G036082P08LogP5_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P08LogP5 := by
  have hBridge1 : q11EdgeS001G036082P08LogP5 = N3.frac (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249) (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP4 = N3.frac (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201) (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1246853150746032431309919318096388445264377468544262870269758815450498086236122252196143201 : Int) * (33415951103373150955449 : Int) * (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 : Int) = (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249 : Int) * 498724574908807643813547762742406012583043015857683136818880059015435796054788578105800291999841 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP4 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249) (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249 : Int) * 419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 = (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249 : Int) * 419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP4 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 4 q11EdgeS001G036082P08LogP4 q11EdgeS001G036082P08LogP5 q11EdgeS001G036082P08LogP4_exact hBridge19
theorem q11EdgeS001G036082P08LogP6_exact : (q11EdgeS001G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P08LogP6 := by
  have hBridge1 : q11EdgeS001G036082P08LogP6 = N3.frac (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801) (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361) := rfl
  have hBridge2 : q11EdgeS001G036082P08LogP5 = N3.frac (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249) (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449) := rfl
  have hBridge3 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hInt4 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge8 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge10 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge9.trans hBridge8
  have hInt11 : (419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41664783918416172140409948201273256184027399300836654755904172629885620605017482315958510584425661277005975252249 : Int) * (33415951103373150955449 : Int) * (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 : Int) = (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801 : Int) * 419108009882722532716575268230853502756876352449867337591284853312671016700181890486391601953344823197572829643522567449 * 840359651335322526197689 := rfl
  have hBridge15 : (q11EdgeS001G036082P08LogP5 * (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801) (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801 : Int) * 352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 = (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801 : Int) * 352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 := rfl
  have hBridge19 : (q11EdgeS001G036082P08LogP5 * (q11EdgeS001G036082P08LogY ^ 2)) = q11EdgeS001G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08LogY ^ 2) 5 q11EdgeS001G036082P08LogP5 q11EdgeS001G036082P08LogP6 q11EdgeS001G036082P08LogP5_exact hBridge19
def q11EdgeS001G036082P08LogPositive : QI := ⟨((317663850183 : Rat) / 1099511627776), ((79415963449 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082P08LogPositive_exact : logPos q11EdgeS001G036082P08LogArgument q11EdgeS001G036082P08LogK = q11EdgeS001G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P08LogArgument q11EdgeS001G036082P08LogK q11EdgeS001G036082P08LogDown q11EdgeS001G036082P08LogUp q11EdgeS001G036082P08LogY q11EdgeS001G036082P08LogH0 q11EdgeS001G036082P08LogP6 q11EdgeS001G036082P08LogPositive
    q11EdgeS001G036082P08LogDown_exact q11EdgeS001G036082P08LogUp_exact q11EdgeS001G036082P08LogY_exact q11EdgeS001G036082P08LogH0_exact q11EdgeS001G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08LogDown = N3.frac (366955509995) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082P08LogUp = N3.frac (733911019991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P08LogY = N3.frac (-182800303893) (916711323883) := rfl
  have hBridge7 : q11EdgeS001G036082P08LogH0 = N3.frac (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428) (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865) := rfl
  have hBridge8 : q11EdgeS001G036082P08LogP6 = N3.frac (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801) (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (366955509995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366955509994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916711323883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916711323882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182800303893 : Int) * 1 < (0 : Int) * 916711323883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182800303892 rfl
  have hBridge16 : q11EdgeS001G036082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P08LogY) = N3.frac (182800303893) (916711323883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182800303893) (916711323883))
  have hInt18 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182800303893 : Int) * (163547826346840119821657693180005307095588377608852701449384259490027005584873073812755571587148350154258734533530533840428 : Int) * (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) = (-29896592357241965923683559276326323688426344626537110512021444192507705823691606096804738665859634741472070100878995184224758769186204 : Int) * 916711323883 * 161356583804848175095881478268878598561397395693198924972644668525378341429570027837260766752037756931065539412756188467865 := rfl
  have hBridge22 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0) = N3.frac (-29896592357241965923683559276326323688426344626537110512021444192507705823691606096804738665859634741472070100878995184224758769186204) (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29896592357241965923683559276326323688426344626537110512021444192507705823691606096804738665859634741472070100878995184224758769186204 : Int) * (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) = (-59793184714483931847367118552652647376852689253074221024042888385015411647383212193609477331719269482944140201757990368449517538372408 : Int) * 1 * 147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) = N3.frac (-59793184714483931847367118552652647376852689253074221024042888385015411647383212193609477331719269482944140201757990368449517538372408) (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322867067638984480634394863049128644746256983638236815282219458217775195031756371506250562686525736414043239316315601629480168481593577668522002971268196763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182800303893 : Int) * (1392268382150402803376102804169517158540901659152415214135288065461175406510801119910585381235424230095693622152409095900105763136054801 : Int) * (322867067638984480634394863049128644746256983638236815282219458217775195031756371506250562686525736414043239316315601629480168481593577668522002971268196763 : Int) = (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 916711323883 * 352201461056885615147097801119056632791400545276596451294171253216888626171407849619086063664638232245515396828501382250204242273402389010425361 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) = N3.frac (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293) (322867067638984480634394863049128644746256983638236815282219458217775195031756371506250562686525736414043239316315601629480168481593577668522002971268196763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916711323883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182800303893 : Int) * (-182800303893 : Int) * (840359651335322526197689 : Int) = (33415951103373150955449 : Int) * 916711323883 * 916711323883 := rfl
  have hBridge37 : (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) = N3.frac (33415951103373150955449) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P08LogY ^ 2) = (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogY) := pow_two q11EdgeS001G036082P08LogY
  have hBridge39 : (q11EdgeS001G036082P08LogY ^ 2) = N3.frac (33415951103373150955449) (840359651335322526197689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840359651335322526197689 - (33415951103373150955449 : Int) * 1) * (840359651335322526197689 : Int) = (806943700231949375242240 : Int) * 1 * 840359651335322526197689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2)) = N3.frac (806943700231949375242240) (840359651335322526197689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (322867067638984480634394863049128644746256983638236815282219458217775195031756371506250562686525736414043239316315601629480168481593577668522002971268196763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840359651335322526197689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310028623851291539849817535215245351153849440373188614518310482325643251910889502133573256671813125055503398568061298113689317120734648996210798651066286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (806943700231949375242240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 840359651335322526197689 * (310028623851291539849817535215245351153849440373188614518310482325643251910889502133573256671813125055503398568061298113689317120734648996210798651066286080 : Int) = (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 322867067638984480634394863049128644746256983638236815282219458217775195031756371506250562686525736414043239316315601629480168481593577668522002971268196763 * (806943700231949375242240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))) = N3.frac (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293) (310028623851291539849817535215245351153849440373188614518310482325643251910889502133573256671813125055503398568061298113689317120734648996210798651066286080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (310028623851291539849817535215245351153849440373188614518310482325643251910889502133573256671813125055503398568061298113689317120734648996210798651066286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * (155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 : Int) = (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 1 * 310028623851291539849817535215245351153849440373188614518310482325643251910889502133573256671813125055503398568061298113689317120734648996210798651066286080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2)))) = N3.frac (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293) (155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G036082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G036082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G036082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733911019991 : Int) * 549755813888 - (366955509995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733911019990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366955509995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (733911019990 : Int) = (1 : Int) * 1099511627776 * (366955509995 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) / q11EdgeS001G036082P08LogDown) = N3.frac (1) (733911019990) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59793184714483931847367118552652647376852689253074221024042888385015411647383212193609477331719269482944140201757990368449517538372408 : Int) * 155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 - (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795) * (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) = (-4824973391812855357916665916091541189528954750281000282538037773250711030440292290218797450442148158237922636805311153380291584462033346988568031382459513953 : Int) * 147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 * 155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) = N3.frac (-4824973391812855357916665916091541189528954750281000282538037773250711030440292290218797450442148158237922636805311153380291584462033346988568031382459513953) (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4824973391812855357916665916091541189528954750281000282538037773250711030440292290218797450442148158237922636805311153380291584462033346988568031382459513953 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) * (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Int) = (328874785330785997659898825801055912507013201408927397194291075013944525930360134142152869308316612566245298593464909954467839080762763982502739530254024660315533521427311 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogK : Rat) * L2.lo)) = N3.frac (328874785330785997659898825801055912507013201408927397194291075013944525930360134142152869308316612566245298593464909954467839080762763982502739530254024660315533521427311) (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59793184714483931847367118552652647376852689253074221024042888385015411647383212193609477331719269482944140201757990368449517538372408 : Int) * 155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 + (254507083357709089289510718976197204068354683763289405948847327581398941503152255506539740677358809038268350600082299492596713872111494327901640293 : Int) * 147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795) * (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) = (-4824973352618764520829466165506890467194585323754378982991469257128222582904855298733350102435028093924666044911985160967617462602139410683397904885606908831 : Int) * 147917407556980607905962100404722795125024305864380789010945483643641280755355927022152480765556202144278849804907239908277581552519795 * 155014311925645769924908767607622675576924720186594307259155241162821625955444751066786628335906562527751699284030649056844658560367324498105399325533143040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) = N3.frac (-4824973352618764520829466165506890467194585323754378982991469257128222582904855298733350102435028093924666044911985160967617462602139410683397904885606908831) (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733911019990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4824973352618764520829466165506890467194585323754378982991469257128222582904855298733350102435028093924666044911985160967617462602139410683397904885606908831 : Int) * 733911019990 + (1 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) * (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) = (-4824973352602500829873527990339855426819449252867782179794218274725849794724673737921835020619990460070884721866618306992153204663715647420471941982115726239 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 * 733911019990 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) / q11EdgeS001G036082P08LogDown)) = N3.frac (-4824973352602500829873527990339855426819449252867782179794218274725849794724673737921835020619990460070884721866618306992153204663715647420471941982115726239) (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4824973352602500829873527990339855426819449252867782179794218274725849794724673737921835020619990460070884721866618306992153204663715647420471941982115726239 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080) * (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Int) = (328874789070176802718862031879581502163244459087818106953358868095154566726122530560390526380453200090581206083294703093236536880749418220771890083908892948389465763636369 : Int) * 11936102018274724284217975105786946019423203454367761658954953569537265198569245832142570381864805314636880844870359977377038709148283986354115748066052014080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) / q11EdgeS001G036082P08LogDown)) + ((q11EdgeS001G036082P08LogK : Rat) * L2.hi)) = N3.frac (328874789070176802718862031879581502163244459087818106953358868095154566726122530560390526380453200090581206083294703093236536880749418220771890083908892948389465763636369) (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317663850183 : Int) * 1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 ≤ (328874785330785997659898825801055912507013201408927397194291075013944525930360134142152869308316612566245298593464909954467839080762763982502739530254024660315533521427311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573162621576882916838900256999547775093233304598031715239981343093045341588788516861143087967632196964414682877518787285680366560370542158790693449913731922436092472590336 rfl
  have hInt115 : (328874785330785997659898825801055912507013201408927397194291075013944525930360134142152869308316612566245298593464909954467839080762763982502739530254024660315533521427311 : Int) * 1099511627776 < ((317663850183 : Int)+1) * 1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565152771706457945837527117438446802259596004328337156349198036326020629649275851591174186303837426089792245840128763047060294025822922726359810477894268077563907527409663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogK : Rat) * L2.lo))) = N3.frac (317663850183) 1099511627776 := root129_rdn_cert (317663850183 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317663853796 : Int)-1) * 1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 < (328874789070176802718862031879581502163244459087818106953358868095154566726122530560390526380453200090581206083294703093236536880749418220771890083908892948389465763636369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481633043137417303874632547956192768682593263750265482181265396530836078447368087696526022507821382717894173923494155845570601824978455049046363734469459386846948144185343 rfl
  have hInt119 : (328874789070176802718862031879581502163244459087818106953358868095154566726122530560390526380453200090581206083294703093236536880749418220771890083908892948389465763636369 : Int) * 1099511627776 ≤ (317663853796 : Int) * 1138315393283340862676427374437994577352829308926368871589179379419065971238064368452317274271469623054206928717647550332740660586193464885150503927808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656682350145923558801794826481801808670236045176103389407913982888229892790696280755791251763648240336312754794153394487170058761215009836104140193338540613153051855814656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) / q11EdgeS001G036082P08LogDown)) + ((q11EdgeS001G036082P08LogK : Rat) * L2.hi))) = N3.frac (317663853796) 1099511627776 := root129_rup_cert (317663853796 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P08LogPositive.lo = N3.frac (317663850183) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G036082P08LogPositive.hi = N3.frac (79415963449) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317663850183 : Int) * 1099511627776 = (317663850183 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogK : Rat) * L2.lo))) = q11EdgeS001G036082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317663853796 : Int) * 274877906944 = (79415963449 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P08LogY * q11EdgeS001G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P08LogY) * q11EdgeS001G036082P08LogP6) / ((1 : Rat) - (q11EdgeS001G036082P08LogY ^ 2))))) + ((q11EdgeS001G036082P08LogUp - q11EdgeS001G036082P08LogDown) / q11EdgeS001G036082P08LogDown)) + ((q11EdgeS001G036082P08LogK : Rat) * L2.hi))) = q11EdgeS001G036082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P08LogValue : QI := ⟨((317663850183 : Rat) / 1099511627776), ((79415963449 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082P08LogValue_exact : logI q11EdgeS001G036082P08LogArgument = q11EdgeS001G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P08LogArgument q11EdgeS001G036082P08LogK q11EdgeS001G036082P08LogPositive q11EdgeS001G036082P08LogValue q11EdgeS001G036082P08LogK_exact q11EdgeS001G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08LogArgument = N3.frac (512773637158268371425120257225463259361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (512773637158268371425120257225463259361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512773637158268371425120257225463259360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P08LogPositive.lo = N3.frac (317663850183) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082P08LogPositive.hi = N3.frac (79415963449) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G036082P08LogValue.lo = N3.frac (317663850183) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082P08LogValue.hi = N3.frac (79415963449) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317663850183 : Int) * 1099511627776 = (317663850183 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082P08LogPositive.lo = q11EdgeS001G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79415963449 : Int) * 274877906944 = (79415963449 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G036082P08LogPositive.hi = q11EdgeS001G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P08AtanMagnitude : Rat := ((22491570443391113231 : Rat) / 2627336321875000000)
def q11EdgeS001G036082P08AtanReduced : Rat := ((2627336321875000000 : Rat) / 22491570443391113231)
def q11EdgeS001G036082P08AtanRatio : Rat := ((2627336321875000000 : Rat) / 22491570443391113231)
def q11EdgeS001G036082P08AtanDown : Rat := ((128438645191 : Rat) / 1099511627776)
def q11EdgeS001G036082P08AtanUp : Rat := ((16054830649 : Rat) / 137438953472)
def q11EdgeS001G036082P08AtanIndex : Nat := 0
theorem q11EdgeS001G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P08AtanArgument = q11EdgeS001G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P08AtanArgument = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (22491570443391113231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22491570443391113231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P08AtanMagnitude = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22491570443391113231 : Int) * 2627336321875000000 = (22491570443391113231 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082P08AtanArgument = q11EdgeS001G036082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P08AtanMagnitude = q11EdgeS001G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P08AtanMagnitude = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (22491570443391113231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19864234121516113230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (22491570443391113231 : Int) = (2627336321875000000 : Int) * 1 * (22491570443391113231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P08AtanMagnitude) = N3.frac (2627336321875000000) (22491570443391113231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P08AtanReduced = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hInt14 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 22491570443391113231 = (2627336321875000000 : Int) * 22491570443391113231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P08AtanMagnitude) = q11EdgeS001G036082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P08AtanIndex_exact : atIdx q11EdgeS001G036082P08AtanReduced = q11EdgeS001G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P08AtanReduced = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (22491570443391113231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22491570443391113230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 22491570443391113231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1472879868391113230 rfl
  have hBridge13 : q11EdgeS001G036082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P08AtanIndex]
theorem q11EdgeS001G036082P08AtanRatio_exact : (q11EdgeS001G036082P08AtanReduced - (q11EdgeS001G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P08AtanReduced * ((q11EdgeS001G036082P08AtanIndex : Rat) / 4)) = q11EdgeS001G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P08AtanReduced = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 22491570443391113231) * (22491570443391113231 : Int) = (2627336321875000000 : Int) * 22491570443391113231 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P08AtanReduced - ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (22491570443391113231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22491570443391113231 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P08AtanReduced * ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P08AtanReduced * ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (22491570443391113231 : Int) = (2627336321875000000 : Int) * 22491570443391113231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P08AtanReduced - ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P08AtanReduced * ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (22491570443391113231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P08AtanRatio = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hInt35 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22491570443391113231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 22491570443391113231 = (2627336321875000000 : Int) * 22491570443391113231 := rfl
  have hBridge38 : ((q11EdgeS001G036082P08AtanReduced - ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P08AtanReduced * ((q11EdgeS001G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P08AtanDown_exact : rdn q11EdgeS001G036082P08AtanRatio = q11EdgeS001G036082P08AtanDown := by
  have hBridge1 : q11EdgeS001G036082P08AtanRatio = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hInt2 : 0 < (22491570443391113231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128438645191 : Int) * 22491570443391113231 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12696183281085377879 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((128438645191 : Int)+1) * 22491570443391113231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9795387162305735351 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P08AtanRatio) = N3.frac (128438645191) 1099511627776 := root129_rdn_cert (128438645191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128438645191 : Int) * 1099511627776 = (128438645191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P08AtanRatio) = q11EdgeS001G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P08AtanUp_exact : rup q11EdgeS001G036082P08AtanRatio = q11EdgeS001G036082P08AtanUp := by
  have hBridge1 : q11EdgeS001G036082P08AtanRatio = N3.frac (2627336321875000000) (22491570443391113231) := rfl
  have hInt2 : 0 < (22491570443391113231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128438645192 : Int)-1) * 22491570443391113231 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12696183281085377878 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (128438645192 : Int) * 22491570443391113231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9795387162305735352 rfl
  have hBridge5 : (rup q11EdgeS001G036082P08AtanRatio) = N3.frac (128438645192) 1099511627776 := root129_rup_cert (128438645192 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P08AtanUp = N3.frac (16054830649) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128438645192 : Int) * 137438953472 = (16054830649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P08AtanRatio) = q11EdgeS001G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P08AtanH0 : Rat := ((8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G036082P08AtanH1 : Rat := ((2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G036082P08AtanH2 : Rat := ((1212615990735128827290700173786323944099098061091503587244799923511670633493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G036082P08AtanH3 : Rat := ((143170193434201576193347132864464553971825262693855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G036082P08AtanH4 : Rat := ((13149715645554424634929607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P08AtanP1 : Rat := ((16496485578499587426481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P08AtanP2 : Rat := ((272134036441644867636037491178733908580043361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P08AtanP3 : Rat := ((4489255207578475740479379456454115999580671175934541845717379642641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P08AtanP4 : Rat := ((74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P08AtanP5 : Rat := ((1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P08AtanP6 : Rat := ((20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P08AtanH6_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 6 0 = q11EdgeS001G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P08AtanH5_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 5 1 = q11EdgeS001G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16496485578499587426481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH6)) = q11EdgeS001G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 5 0 q11EdgeS001G036082P08AtanH6 q11EdgeS001G036082P08AtanH5 q11EdgeS001G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88e9e0a8eb2408be : q11EdgeS001G036082P08AtanH4 = N3.frac (13149715645554424634929607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanH4_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 4 2 = q11EdgeS001G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH4 = N3.frac (13149715645554424634929607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_88e9e0a8eb2408be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16496485578499587426481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16496485578499587426481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH5) = N3.frac (-16496485578499587426481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16496485578499587426481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13149715645554424634929607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH5)) = N3.frac (13149715645554424634929607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13149715645554424634929607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13149715645554424634929607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH5)) = q11EdgeS001G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 4 1 q11EdgeS001G036082P08AtanH5 q11EdgeS001G036082P08AtanH4 q11EdgeS001G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a307243cc8f2c1c : q11EdgeS001G036082P08AtanH3 = N3.frac (143170193434201576193347132864464553971825262693855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanH3_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 3 3 = q11EdgeS001G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH3 = N3.frac (143170193434201576193347132864464553971825262693855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a307243cc8f2c1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH4 = N3.frac (13149715645554424634929607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_88e9e0a8eb2408be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16496485578499587426481 : Int) * (13149715645554424634929607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-216924094508258958402523653492494996301722722967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH4) = N3.frac (-216924094508258958402523653492494996301722722967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-216924094508258958402523653492494996301722722967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143170193434201576193347132864464553971825262693855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH4)) = N3.frac (143170193434201576193347132864464553971825262693855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143170193434201576193347132864464553971825262693855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143170193434201576193347132864464553971825262693855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH4)) = q11EdgeS001G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 3 2 q11EdgeS001G036082P08AtanH4 q11EdgeS001G036082P08AtanH3 q11EdgeS001G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_154627b9ea4f7342 : q11EdgeS001G036082P08AtanH2 = N3.frac (1212615990735128827290700173786323944099098061091503587244799923511670633493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanH2_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 2 4 = q11EdgeS001G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH2 = N3.frac (1212615990735128827290700173786323944099098061091503587244799923511670633493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_154627b9ea4f7342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH3 = N3.frac (143170193434201576193347132864464553971825262693855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a307243cc8f2c1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16496485578499587426481 : Int) * (143170193434201576193347132864464553971825262693855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2361805031258302622104998845703717473869655888660070146694634796822974255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH3) = N3.frac (-2361805031258302622104998845703717473869655888660070146694634796822974255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2361805031258302622104998845703717473869655888660070146694634796822974255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212615990735128827290700173786323944099098061091503587244799923511670633493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH3)) = N3.frac (1212615990735128827290700173786323944099098061091503587244799923511670633493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212615990735128827290700173786323944099098061091503587244799923511670633493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212615990735128827290700173786323944099098061091503587244799923511670633493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH3)) = q11EdgeS001G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 2 3 q11EdgeS001G036082P08AtanH3 q11EdgeS001G036082P08AtanH2 q11EdgeS001G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f21fb652d4e16ea5 : q11EdgeS001G036082P08AtanH1 = N3.frac (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanH1_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 1 5 = q11EdgeS001G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH1 = N3.frac (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f21fb652d4e16ea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH2 = N3.frac (1212615990735128827290700173786323944099098061091503587244799923511670633493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_154627b9ea4f7342
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16496485578499587426481 : Int) * (1212615990735128827290700173786323944099098061091503587244799923511670633493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20003902203420042019494159380536343016953338404429609971693067888712186971240339439909670833728133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH2) = N3.frac (-20003902203420042019494159380536343016953338404429609971693067888712186971240339439909670833728133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20003902203420042019494159380536343016953338404429609971693067888712186971240339439909670833728133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH2)) = N3.frac (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH2)) = q11EdgeS001G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 1 4 q11EdgeS001G036082P08AtanH2 q11EdgeS001G036082P08AtanH1 q11EdgeS001G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27e2f484f2826cc7 : q11EdgeS001G036082P08AtanH0 = N3.frac (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanH0_exact : hsum (-q11EdgeS001G036082P08AtanDown ^ 2) 0 6 = q11EdgeS001G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge8 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (-16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P08AtanH0 = N3.frac (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27e2f484f2826cc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P08AtanH1 = N3.frac (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f21fb652d4e16ea5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16496485578499587426481 : Int) * (2447061124285231103146755911245296349349170384917504339317139989145951596305399495836611539578017147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40367908546478301420980850404761703693937550592143855405170934369521867197608739097695141668886743704439294829190619869707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH1) = N3.frac (-40367908546478301420980850404761703693937550592143855405170934369521867197608739097695141668886743704439294829190619869707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40367908546478301420980850404761703693937550592143855405170934369521867197608739097695141668886743704439294829190619869707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH1)) = N3.frac (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P08AtanDown ^ 2)) * q11EdgeS001G036082P08AtanH1)) = q11EdgeS001G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P08AtanDown ^ 2) 0 5 q11EdgeS001G036082P08AtanH1 q11EdgeS001G036082P08AtanH0 q11EdgeS001G036082P08AtanH1_exact hBridge33
theorem q11EdgeS001G036082P08AtanP0_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05f5457f3e3c8668 : q11EdgeS001G036082P08AtanP1 = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP1_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP1 = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05f5457f3e3c8668
  have hBridge2 : q11EdgeS001G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP0 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16496485578499587426481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16496485578499587426481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP0 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 0 q11EdgeS001G036082P08AtanP0 q11EdgeS001G036082P08AtanP1 q11EdgeS001G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_596ec8f069a485cc : q11EdgeS001G036082P08AtanP2 = N3.frac (272134036441644867636037491178733908580043361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP2_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP2 = N3.frac (272134036441644867636037491178733908580043361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_596ec8f069a485cc
  have hBridge2 : q11EdgeS001G036082P08AtanP1 = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05f5457f3e3c8668
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16496485578499587426481 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (272134036441644867636037491178733908580043361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP1 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (272134036441644867636037491178733908580043361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272134036441644867636037491178733908580043361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (272134036441644867636037491178733908580043361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP1 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 1 q11EdgeS001G036082P08AtanP1 q11EdgeS001G036082P08AtanP2 q11EdgeS001G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4a53db03a6824bb2 : q11EdgeS001G036082P08AtanP3 = N3.frac (4489255207578475740479379456454115999580671175934541845717379642641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP3_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP3 = N3.frac (4489255207578475740479379456454115999580671175934541845717379642641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a53db03a6824bb2
  have hBridge2 : q11EdgeS001G036082P08AtanP2 = N3.frac (272134036441644867636037491178733908580043361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_596ec8f069a485cc
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272134036441644867636037491178733908580043361 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4489255207578475740479379456454115999580671175934541845717379642641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP2 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (4489255207578475740479379456454115999580671175934541845717379642641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4489255207578475740479379456454115999580671175934541845717379642641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4489255207578475740479379456454115999580671175934541845717379642641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP2 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 2 q11EdgeS001G036082P08AtanP2 q11EdgeS001G036082P08AtanP3 q11EdgeS001G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0416ebef68a10d2 : q11EdgeS001G036082P08AtanP4 = N3.frac (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP4_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP4 = N3.frac (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0416ebef68a10d2
  have hBridge2 : q11EdgeS001G036082P08AtanP3 = N3.frac (4489255207578475740479379456454115999580671175934541845717379642641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a53db03a6824bb2
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4489255207578475740479379456454115999580671175934541845717379642641 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP3 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP3 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 3 q11EdgeS001G036082P08AtanP3 q11EdgeS001G036082P08AtanP4 q11EdgeS001G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ddfd3a2b365ed5c7 : q11EdgeS001G036082P08AtanP5 = N3.frac (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP5_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP5 = N3.frac (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddfd3a2b365ed5c7
  have hBridge2 : q11EdgeS001G036082P08AtanP4 = N3.frac (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0416ebef68a10d2
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74056933790022496812011512152819587625719368519254824617850088079593799778419876640176321 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP4 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP4 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 4 q11EdgeS001G036082P08AtanP4 q11EdgeS001G036082P08AtanP5 q11EdgeS001G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_42c436b5fb8adfd2 : q11EdgeS001G036082P08AtanP6 = N3.frac (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanP6_exact : (q11EdgeS001G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P08AtanP6 = N3.frac (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42c436b5fb8adfd2
  have hBridge2 : q11EdgeS001G036082P08AtanP5 = N3.frac (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddfd3a2b365ed5c7
  have hBridge3 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128438645191 : Int) * (128438645191 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16496485578499587426481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P08AtanDown ^ 2) = (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanDown) := pow_two q11EdgeS001G036082P08AtanDown
  have hBridge10 : (q11EdgeS001G036082P08AtanDown ^ 2) = N3.frac (16496485578499587426481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1221679140255004911920130036216366917508959218422975241980134304897723563941666532546352548964921715058464556401 : Int) * (16496485578499587426481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P08AtanP5 * (q11EdgeS001G036082P08AtanDown ^ 2)) = N3.frac (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P08AtanP5 * (q11EdgeS001G036082P08AtanDown ^ 2)) = q11EdgeS001G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P08AtanDown ^ 2) 5 q11EdgeS001G036082P08AtanP5 q11EdgeS001G036082P08AtanP6 q11EdgeS001G036082P08AtanP5_exact hBridge19
def q11EdgeS001G036082P08AtanSeries : QI := ⟨((17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Rat) / (45045 * 2 ^ 520)), ((17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082P08AtanShifted : QI := ⟨((17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Rat) / (45045 * 2 ^ 520)), ((17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082P08AtanPositive : QI := ⟨((4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G036082P08AtanValue : QI := ⟨((399812412581 : Rat) / 274877906944), ((799624825163 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cc0c8e22fb726269 : q11EdgeS001G036082P08AtanSeries.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f537a9eb2e4d181 : q11EdgeS001G036082P08AtanSeries.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanSeries_exact : atser q11EdgeS001G036082P08AtanRatio = q11EdgeS001G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P08AtanRatio q11EdgeS001G036082P08AtanDown q11EdgeS001G036082P08AtanUp q11EdgeS001G036082P08AtanH0 q11EdgeS001G036082P08AtanP6 q11EdgeS001G036082P08AtanSeries
    q11EdgeS001G036082P08AtanDown_exact q11EdgeS001G036082P08AtanUp_exact q11EdgeS001G036082P08AtanH0_exact q11EdgeS001G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08AtanDown = N3.frac (128438645191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P08AtanUp = N3.frac (16054830649) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G036082P08AtanH0 = N3.frac (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27e2f484f2826cc7
  have hBridge7 : q11EdgeS001G036082P08AtanP6 = N3.frac (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_42c436b5fb8adfd2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128438645191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128438645191 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (128438645191 : Int) * (8907127919024659961736779080585674440858493021561115616553063736043822143090746000294026007446790842220965196056379444678133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1144019442462458479604933804466494635986861298635237641596588159617741350263941557647266788047384692795606611237845071927080337583308403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) = N3.frac (1144019442462458479604933804466494635986861298635237641596588159617741350263941557647266788047384692795606611237845071927080337583308403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128438645191 : Int) * (20153412318770463309475103984354106387255065507314690738369061087712385069505060296661141071904488998141705761462955176965728865454881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) = N3.frac (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat)) = N3.frac (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1144019442462458479604933804466494635986861298635237641596588159617741350263941557647266788047384692795606611237845071927080337583308403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) - ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat))) = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1144019442462458479604933804466494635986861298635237641596588159617741350263941557647266788047384692795606611237845071927080337583308403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2588476974198488126376356509094287485576520203111453978927277647056495555798526313421921500091538081072485604636060981064637865716866437578127271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17979450347750952432434925826108841659754179859368195029792186342019867752650951042649651751972926430303788939475405984967257190539567613184773180359141929354079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) + ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat))) = N3.frac (17979450347750952432434925826108841659754179859368195029792186342019867752650951042649651751972926430303788939475405984967257190539567613184773180359141929354079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16054830649 : Int) * 1099511627776 - (128438645191 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P08AtanUp - q11EdgeS001G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17979450347750952432434925826108841659754179859368195029792186342019867752650951042649651751972926430303788939475405984967257190539567613184773180359141929354079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) + ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P08AtanUp - q11EdgeS001G036082P08AtanDown)) = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P08AtanSeries.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc0c8e22fb726269
  have hBridge52 : q11EdgeS001G036082P08AtanSeries.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f537a9eb2e4d181
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) - ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat))) = q11EdgeS001G036082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanH0) + ((q11EdgeS001G036082P08AtanDown * q11EdgeS001G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P08AtanUp - q11EdgeS001G036082P08AtanDown)) = q11EdgeS001G036082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fda918a4ae7c3e03 : q11EdgeS001G036082P08AtanShifted.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8453d3a8d8c8db72 : q11EdgeS001G036082P08AtanShifted.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanShifted_exact : atanS q11EdgeS001G036082P08AtanReduced = q11EdgeS001G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P08AtanReduced q11EdgeS001G036082P08AtanRatio q11EdgeS001G036082P08AtanIndex q11EdgeS001G036082P08AtanSeries q11EdgeS001G036082P08AtanShifted
    q11EdgeS001G036082P08AtanIndex_exact q11EdgeS001G036082P08AtanRatio_exact q11EdgeS001G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08AtanSeries.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc0c8e22fb726269
  have hBridge5 : q11EdgeS001G036082P08AtanSeries.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f537a9eb2e4d181
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P08AtanSeries.lo) = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P08AtanSeries.hi) = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P08AtanShifted.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fda918a4ae7c3e03
  have hBridge17 : q11EdgeS001G036082P08AtanShifted.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8453d3a8d8c8db72
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P08AtanSeries.lo) = q11EdgeS001G036082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P08AtanSeries.hi) = q11EdgeS001G036082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d72d4faff7e2dbe4 : q11EdgeS001G036082P08AtanPositive.lo = N3.frac (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdcfb71dd560c968 : q11EdgeS001G036082P08AtanPositive.hi = N3.frac (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P08AtanPositive_exact : atanP q11EdgeS001G036082P08AtanMagnitude = q11EdgeS001G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P08AtanMagnitude q11EdgeS001G036082P08AtanReduced q11EdgeS001G036082P08AtanShifted q11EdgeS001G036082P08AtanPositive
    q11EdgeS001G036082P08AtanReduced_exact q11EdgeS001G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08AtanMagnitude = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (22491570443391113231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19864234121516113230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P08AtanShifted.lo = N3.frac (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fda918a4ae7c3e03
  have hBridge24 : q11EdgeS001G036082P08AtanShifted.hi = N3.frac (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8453d3a8d8c8db72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17979450347891571595883909696171425706970213035610640633128529967510318477897275912624788094331245618716283935316300389079620951867893067249246721170763770331999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P08AtanShifted.hi) = N3.frac (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17979450347733014287003730303393053509146156447093149744784623965945901718556849528447967964620912514308154580573573659727129287940789672775355295946725507366049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P08AtanShifted.lo) = N3.frac (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P08AtanPositive.lo = N3.frac (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72d4faff7e2dbe4
  have hBridge46 : q11EdgeS001G036082P08AtanPositive.hi = N3.frac (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdcfb71dd560c968
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P08AtanShifted.hi) = q11EdgeS001G036082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P08AtanShifted.lo) = q11EdgeS001G036082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P08AtanValue_exact : atanI q11EdgeS001G036082P08AtanArgument = q11EdgeS001G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P08AtanArgument q11EdgeS001G036082P08AtanMagnitude q11EdgeS001G036082P08AtanPositive q11EdgeS001G036082P08AtanValue
    q11EdgeS001G036082P08AtanMagnitude_exact q11EdgeS001G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08AtanArgument = N3.frac (22491570443391113231) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (22491570443391113231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22491570443391113231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P08AtanPositive.lo = N3.frac (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d72d4faff7e2dbe4
  have hBridge10 : q11EdgeS001G036082P08AtanPositive.hi = N3.frac (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdcfb71dd560c968
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1599249650324 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1877216997579818366196871848745207179047270124337277768996675889134340878444605771826707144291224776665564756039601537224543417933462506192732663817897129920112748749737951232 rfl
  have hInt13 : (4289343795294387220240582386458481880507701041935047103700806855053336020903902078404091411739775184173749016946009591563480074814436861982092775857767442061805523527728030557 : Int) * 1099511627776 < ((1599249650324 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1071780601073815844498010749126776897184702694942919299848821304383466058736365534667630881885182278511669057690917330747660408488725644409011006687371708479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P08AtanPositive.lo) = N3.frac (1599249650324) 1099511627776 := root129_rdn_cert (1599249650324 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1599249650326 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2253407189465329644757339850080438896338832046401912825592162831501355447019519257662987713353685663506500494284903642691822868454371165062991164227619120825878453218101428223 rfl
  have hInt17 : (4289343795297411460918477768753705698034565206139721715403223471193736044168898805402885054002247368289688750494683503238453990768906095163084841766154747388597162717656718499 : Int) * 1099511627776 ≤ (1599249650326 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 695590409188304565937542747791545179893140772878284243253334362016451490161452048831350312822721391670733319445615225280380957967816985538752506277649717574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G036082P08AtanPositive.hi) = N3.frac (1599249650326) 1099511627776 := root129_rup_cert (1599249650326 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P08AtanValue.lo = N3.frac (399812412581) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G036082P08AtanValue.hi = N3.frac (799624825163) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599249650324 : Int) * 274877906944 = (399812412581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P08AtanPositive.lo) = q11EdgeS001G036082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599249650326 : Int) * 549755813888 = (799624825163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P08AtanPositive.hi) = q11EdgeS001G036082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P08 : EV := ⟨⟨((-865141276179 : Rat) / 1099511627776), ((-108142659263 : Rat) / 137438953472)⟩, ⟨((317663850183 : Rat) / 2199023255552), ((79415963449 : Rat) / 549755813888)⟩, ⟨((399812412581 : Rat) / 274877906944), ((799624825163 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G036082P08AtU_exact : edge q11EdgeS001G036082P08U q11EdgeS001G036082Y = q11EdgeS001G036082P08 := by
  refine q11Edge082_exact q11EdgeS001G036082P08U q11EdgeS001G036082Y q11EdgeS001G036082P08LogArgument q11EdgeS001G036082P08AtanArgument q11EdgeS001G036082P08LogValue q11EdgeS001G036082P08AtanValue q11EdgeS001G036082P08
    q11EdgeS001G036082P08LogArgument_exact q11EdgeS001G036082P08AtanArgument_exact q11EdgeS001G036082P08LogValue_exact q11EdgeS001G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P08U = N3.frac (22491570443391113231) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (22491570443391113231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22491570443391113231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P08LogValue.lo = N3.frac (317663850183) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082P08LogValue.hi = N3.frac (79415963449) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317663850183 : Int) * (2199023255552 : Int) = (317663850183 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) = N3.frac (317663850183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79415963449 : Int) * (549755813888 : Int) = (79415963449 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) = N3.frac (79415963449) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P08AtanValue.lo = N3.frac (399812412581) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G036082P08AtanValue.hi = N3.frac (799624825163) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317663850183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881359405369 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881359405369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22491570443391113231 : Int) * (-1881359405369 : Int) * (43097877039446460548450877440000 : Int) = (-42314727595193280464173108337239 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (-42314727595193280464173108337239) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134680865748270189213908992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (399812412581 : Int) * (134680865748270189213908992 : Int) = (26261041837763362887734375 : Int) * 3919729082503769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.lo) = N3.frac (26261041837763362887734375) (134680865748270189213908992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134680865748270189213908992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42314727595193280464173108337239 : Int) * 134680865748270189213908992 + (26261041837763362887734375 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (-33911194207109004340098108337239 : Int) * 43097877039446460548450877440000 * 134680865748270189213908992 := rfl
  have hBridge57 : ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.lo)) = N3.frac (-33911194207109004340098108337239) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79415963449 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470339850439 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470339850439) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22491570443391113231 : Int) * (-470339850439 : Int) * (10774469259861615137112719360000 : Int) = (-10578681878482809113050254058409 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10578681878482809113050254058409) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (799624825163 : Int) * (269361731496540378427817984 : Int) = (52522083675592409183515625 : Int) * 3919729082503769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.hi) = N3.frac (52522083675592409183515625) (269361731496540378427817984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10578681878482809113050254058409 : Int) * 269361731496540378427817984 + (52522083675592409183515625 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-8477798531459112745709629058409 : Int) * 10774469259861615137112719360000 * 269361731496540378427817984 := rfl
  have hBridge77 : ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.hi)) = N3.frac (-8477798531459112745709629058409) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-865141276179 : Int) * 43097877039446460548450877440000 ≤ (-33911194207109004340098108337239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25850169583448564517870854209536 rfl
  have hInt80 : (-33911194207109004340098108337239 : Int) * 1099511627776 < ((-865141276179 : Int)+1) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17247707455997896030580023230463 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.lo))) = N3.frac (-865141276179) 1099511627776 := root129_rdn_cert (-865141276179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-865141274104 : Int)-1) * 10774469259861615137112719360000 < (-8477798531459112745709629058409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242656280949291863270402031615 rfl
  have hInt84 : (-8477798531459112745709629058409 : Int) * 1099511627776 ≤ (-865141274104 : Int) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10531812978912323273842317328384 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.hi))) = N3.frac (-865141274104) 1099511627776 := root129_rup_cert (-865141274104 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P08.g.lo = N3.frac (-865141276179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-865141276179 : Int) * 1099511627776 = (-865141276179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.lo))) = q11EdgeS001G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P08.g.hi = N3.frac (-108142659263) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-865141274104 : Int) * 137438953472 = (-108142659263 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P08AtanValue.hi))) = q11EdgeS001G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P08.l.lo = N3.frac (317663850183) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317663850183 : Int) * 2199023255552 = (317663850183 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.lo) = q11EdgeS001G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P08.l.hi = N3.frac (79415963449) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79415963449 : Int) * 549755813888 = (79415963449 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P08LogValue.hi) = q11EdgeS001G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P08.a.lo = N3.frac (399812412581) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (399812412581 : Int) * 274877906944 = (399812412581 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G036082P08AtanValue.lo = q11EdgeS001G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P08.a.hi = N3.frac (799624825163) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (799624825163 : Int) * 549755813888 = (799624825163 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G036082P08AtanValue.hi = q11EdgeS001G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P08_exact : edge (q11EdgeS001G036082X - pinnedEdge 8) q11EdgeS001G036082Y = q11EdgeS001G036082P08 := by
  rw [q11EdgeS001G036082P08U_exact]
  exact q11EdgeS001G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
