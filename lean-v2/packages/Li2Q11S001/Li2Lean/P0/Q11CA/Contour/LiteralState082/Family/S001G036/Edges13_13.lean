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
def q11EdgeS001G036082F04U : Rat := ((135183781565374471981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082F04LogArgument : Rat := ((18281557694463122579792089514794554064361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082F04AtanArgument : Rat := ((135183781565374471981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082F04U_exact : q11EdgeS001G036082X + frequencyEdge 4 = q11EdgeS001G036082F04U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 2 + (9 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (135183781565374471981 : Int) * 19598645412518845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G036082X + frequencyEdge 4) = N3.frac (135183781565374471981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082F04U = N3.frac (135183781565374471981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (135183781565374471981 : Int) * 19598645412518845000 = (135183781565374471981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X + frequencyEdge 4) = q11EdgeS001G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082F04LogArgument_exact : q11EdgeS001G036082F04U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082F04LogArgument := by
  have hBridge1 : q11EdgeS001G036082F04U = N3.frac (135183781565374471981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135183781565374471981 : Int) * (135183781565374471981 : Int) * (384106902005645968101847480134025000000 : Int) = (18274654798314878926188573889794554064361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082F04U * q11EdgeS001G036082F04U) = N3.frac (18274654798314878926188573889794554064361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04U ^ 2) = (q11EdgeS001G036082F04U * q11EdgeS001G036082F04U) := pow_two q11EdgeS001G036082F04U
  have hBridge8 : (q11EdgeS001G036082F04U ^ 2) = N3.frac (18274654798314878926188573889794554064361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((18274654798314878926188573889794554064361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082F04U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082F04LogArgument = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 = (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082F04U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082F04AtanArgument_exact : q11EdgeS001G036082F04U / q11EdgeS001G036082Y = q11EdgeS001G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G036082F04U = N3.frac (135183781565374471981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135183781565374471981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (135183781565374471981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082F04U / q11EdgeS001G036082Y) = N3.frac (135183781565374471981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082F04AtanArgument = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135183781565374471981 : Int) * 2627336321875000000 = (135183781565374471981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082F04U / q11EdgeS001G036082Y) = q11EdgeS001G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082F04LogK : Int := 6
def q11EdgeS001G036082F04LogDown : Rat := ((204418853209 : Rat) / 274877906944)
def q11EdgeS001G036082F04LogUp : Rat := ((817675412837 : Rat) / 1099511627776)
def q11EdgeS001G036082F04LogY : Rat := ((-70459053735 : Rat) / 479296760153)
theorem q11EdgeS001G036082F04LogK_exact : logRed q11EdgeS001G036082F04LogArgument = q11EdgeS001G036082F04LogK := by
  have hBridge1 : q11EdgeS001G036082F04LogArgument = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5074142346791396657068867785301150759 : Int) * 18281557694463122579792089514794554064361 + (241503668844310175015150979888974314314 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082F04LogArgument.num = (18281557694463122579792089514794554064361 : Int) ∧ q11EdgeS001G036082F04LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-5074142346791396657068867785301150759) (241503668844310175015150979888974314314) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18281557694463122579792089514794554064361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18281557694463122579792089514794554064361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18281557694463122579792089514794554064361 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (18281557694463122579792089514794554064361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082F04LogArgument / pow2z (5 : Int)) = N3.frac (18281557694463122579792089514794554064361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12291420864180670979259119364288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12291420864180670979259119364288799999999 rfl
  have hInt41 : (4 : Int) * 12291420864180670979259119364288800000000 < (18281557694463122579792089514794554064361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678989626666683822339791087228462193082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18281557694463122579792089514794554064361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G036082F04LogDown_exact : rdn (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK) = q11EdgeS001G036082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogArgument = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24582841728361341958518238728577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18281557694463122579792089514794554064361 : Int) * 1 * (24582841728361341958518238728577600000000 : Int) = (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK) = N3.frac (18281557694463122579792089514794554064361) (24582841728361341958518238728577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24582841728361341958518238728577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817675412836 : Int) * 24582841728361341958518238728577600000000 ≤ (18281557694463122579792089514794554064361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97514396651146834769342463526179291136 rfl
  have hInt18 : (18281557694463122579792089514794554064361 : Int) * 1099511627776 < ((817675412836 : Int)+1) * 24582841728361341958518238728577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24485327331710195123748896265051420708863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK)) = N3.frac (817675412836) 1099511627776 := root129_rdn_cert (817675412836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F04LogDown = N3.frac (204418853209) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817675412836 : Int) * 274877906944 = (204418853209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK)) = q11EdgeS001G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F04LogUp_exact : rup (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK) = q11EdgeS001G036082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogArgument = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24582841728361341958518238728577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18281557694463122579792089514794554064361 : Int) * 1 * (24582841728361341958518238728577600000000 : Int) = (18281557694463122579792089514794554064361 : Int) * 384106902005645968101847480134025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK) = N3.frac (18281557694463122579792089514794554064361) (24582841728361341958518238728577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24582841728361341958518238728577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817675412837 : Int)-1) * 24582841728361341958518238728577600000000 < (18281557694463122579792089514794554064361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97514396651146834769342463526179291135 rfl
  have hInt18 : (18281557694463122579792089514794554064361 : Int) * 1099511627776 ≤ (817675412837 : Int) * 24582841728361341958518238728577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24485327331710195123748896265051420708864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK)) = N3.frac (817675412837) 1099511627776 := root129_rup_cert (817675412837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F04LogUp = N3.frac (817675412837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817675412837 : Int) * 1099511627776 = (817675412837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082F04LogArgument / pow2z q11EdgeS001G036082F04LogK)) = q11EdgeS001G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F04LogY_exact : logCoordinate q11EdgeS001G036082F04LogDown = q11EdgeS001G036082F04LogY := by
  have hBridge1 : q11EdgeS001G036082F04LogDown = N3.frac (204418853209) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204418853209 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70459053735 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082F04LogDown - (1 : Rat)) = N3.frac (-70459053735) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204418853209 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479296760153 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082F04LogDown + (1 : Rat)) = N3.frac (479296760153) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70459053735 : Int) * 274877906944 * (479296760153 : Int) = (-70459053735 : Int) * 274877906944 * (479296760153 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082F04LogDown - (1 : Rat)) / (q11EdgeS001G036082F04LogDown + (1 : Rat))) = N3.frac (-70459053735) (479296760153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082F04LogDown = ((q11EdgeS001G036082F04LogDown - (1 : Rat)) / (q11EdgeS001G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082F04LogDown = N3.frac (-70459053735) (479296760153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt23 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70459053735 : Int) * 479296760153 = (-70459053735 : Int) * 479296760153 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082F04LogDown = q11EdgeS001G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082F04LogH0 : Rat := ((7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364 : Rat) / 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539)
def q11EdgeS001G036082F04LogH1 : Rat := ((31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011 : Rat) / 91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713)
def q11EdgeS001G036082F04LogH2 : Rat := ((135451912746163587608312068465984667536887987515778974524133814383133344 : Rat) / 666790877617023989005571318636971984491546650228942366395765856443781095)
def q11EdgeS001G036082F04LogH3 : Rat := ((590441122378615697564544146486629687012235240791 : Rat) / 4063578918525368539090736628419398196694474718637)
def q11EdgeS001G036082F04LogH4 : Rat := ((2571659531503871051469524 : Rat) / 22742813045023078449757491)
def q11EdgeS001G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F04LogP1 : Rat := ((4964478253231617450225 : Rat) / 229725384293162408583409)
def q11EdgeS001G036082F04LogP2 : Rat := ((24646044326809651598368291557098730352550625 : Rat) / 52773752188641149858321254914537638918110061281)
def q11EdgeS001G036082F04LogP3 : Rat := ((122354751088628994175714051832114814070093203816900716087730140625 : Rat) / 12123470502127708891010387611581308808937211822344406661741197389886929)
def q11EdgeS001G036082F04LogP4 : Rat := ((607427500959066212640658861689034065754174051036465141173835304887661020704443187890625 : Rat) / 2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961)
def q11EdgeS001G036082F04LogP5 : Rat := ((3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625 : Rat) / 639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049)
def q11EdgeS001G036082F04LogP6 : Rat := ((14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625 : Rat) / 146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041)
theorem q11EdgeS001G036082F04LogH6_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 6 0 = q11EdgeS001G036082F04LogH6 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082F04LogH5_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 5 1 = q11EdgeS001G036082F04LogH5 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229725384293162408583409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH6)) = q11EdgeS001G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 5 0 q11EdgeS001G036082F04LogH6 q11EdgeS001G036082F04LogH5 q11EdgeS001G036082F04LogH6_exact hBridge32
theorem q11EdgeS001G036082F04LogH4_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 4 2 = q11EdgeS001G036082F04LogH4 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH4 = N3.frac (2571659531503871051469524) (22742813045023078449757491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2526979227224786494417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (1 : Int) * (2526979227224786494417499 : Int) = (4964478253231617450225 : Int) * 229725384293162408583409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH5) = N3.frac (4964478253231617450225) (2526979227224786494417499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2526979227224786494417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22742813045023078449757491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2526979227224786494417499 + (4964478253231617450225 : Int) * 9) * (22742813045023078449757491 : Int) = (2571659531503871051469524 : Int) * 9 * 2526979227224786494417499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH5)) = N3.frac (2571659531503871051469524) (22742813045023078449757491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22742813045023078449757491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22742813045023078449757491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2571659531503871051469524 : Int) * 22742813045023078449757491 = (2571659531503871051469524 : Int) * 22742813045023078449757491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH5)) = q11EdgeS001G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 4 1 q11EdgeS001G036082F04LogH5 q11EdgeS001G036082F04LogH4 q11EdgeS001G036082F04LogH5_exact hBridge32
theorem q11EdgeS001G036082F04LogH3_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 3 3 = q11EdgeS001G036082F04LogH3 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH3 = N3.frac (590441122378615697564544146486629687012235240791) (4063578918525368539090736628419398196694474718637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH4 = N3.frac (2571659531503871051469524) (22742813045023078449757491) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22742813045023078449757491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (580511274075052648441533804059914028099210674091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (2571659531503871051469524 : Int) * (580511274075052648441533804059914028099210674091 : Int) = (1418549757651864160430048918102236987574938100 : Int) * 229725384293162408583409 * 22742813045023078449757491 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH4) = N3.frac (1418549757651864160430048918102236987574938100) (580511274075052648441533804059914028099210674091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (580511274075052648441533804059914028099210674091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4063578918525368539090736628419398196694474718637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 580511274075052648441533804059914028099210674091 + (1418549757651864160430048918102236987574938100 : Int) * 7) * (4063578918525368539090736628419398196694474718637 : Int) = (590441122378615697564544146486629687012235240791 : Int) * 7 * 580511274075052648441533804059914028099210674091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH4)) = N3.frac (590441122378615697564544146486629687012235240791) (4063578918525368539090736628419398196694474718637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4063578918525368539090736628419398196694474718637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4063578918525368539090736628419398196694474718637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590441122378615697564544146486629687012235240791 : Int) * 4063578918525368539090736628419398196694474718637 = (590441122378615697564544146486629687012235240791 : Int) * 4063578918525368539090736628419398196694474718637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH4)) = q11EdgeS001G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 3 2 q11EdgeS001G036082F04LogH4 q11EdgeS001G036082F04LogH3 q11EdgeS001G036082F04LogH4_exact hBridge32
theorem q11EdgeS001G036082F04LogH2_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 2 4 = q11EdgeS001G036082F04LogH2 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH2 = N3.frac (135451912746163587608312068465984667536887987515778974524133814383133344) (666790877617023989005571318636971984491546650228942366395765856443781095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH3 = N3.frac (590441122378615697564544146486629687012235240791) (4063578918525368539090736628419398196694474718637) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4063578918525368539090736628419398196694474718637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133358175523404797801114263727394396898309330045788473279153171288756219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (590441122378615697564544146486629687012235240791 : Int) * (133358175523404797801114263727394396898309330045788473279153171288756219 : Int) = (418747444551757961439560947718054127715731493998100248996128618875425 : Int) * 229725384293162408583409 * 4063578918525368539090736628419398196694474718637 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH3) = N3.frac (418747444551757961439560947718054127715731493998100248996128618875425) (133358175523404797801114263727394396898309330045788473279153171288756219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133358175523404797801114263727394396898309330045788473279153171288756219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (666790877617023989005571318636971984491546650228942366395765856443781095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133358175523404797801114263727394396898309330045788473279153171288756219 + (418747444551757961439560947718054127715731493998100248996128618875425 : Int) * 5) * (666790877617023989005571318636971984491546650228942366395765856443781095 : Int) = (135451912746163587608312068465984667536887987515778974524133814383133344 : Int) * 5 * 133358175523404797801114263727394396898309330045788473279153171288756219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH3)) = N3.frac (135451912746163587608312068465984667536887987515778974524133814383133344) (666790877617023989005571318636971984491546650228942366395765856443781095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (666790877617023989005571318636971984491546650228942366395765856443781095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (666790877617023989005571318636971984491546650228942366395765856443781095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135451912746163587608312068465984667536887987515778974524133814383133344 : Int) * 666790877617023989005571318636971984491546650228942366395765856443781095 = (135451912746163587608312068465984667536887987515778974524133814383133344 : Int) * 666790877617023989005571318636971984491546650228942366395765856443781095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH3)) = q11EdgeS001G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 2 3 q11EdgeS001G036082F04LogH3 q11EdgeS001G036082F04LogH2 q11EdgeS001G036082F04LogH3_exact hBridge32
theorem q11EdgeS001G036082F04LogH1_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 1 5 = q11EdgeS001G036082F04LogH1 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH1 = N3.frac (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011) (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH2 = N3.frac (135451912746163587608312068465984667536887987515778974524133814383133344) (666790877617023989005571318636971984491546650228942366395765856443781095) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (666790877617023989005571318636971984491546650228942366395765856443781095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (135451912746163587608312068465984667536887987515778974524133814383133344 : Int) * (30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571 : Int) = (134489615037391133304058226749880719906500497031571708035907940640189840620258561676691560480 : Int) * 229725384293162408583409 * 666790877617023989005571318636971984491546650228942366395765856443781095 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH2) = N3.frac (134489615037391133304058226749880719906500497031571708035907940640189840620258561676691560480) (30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571 + (134489615037391133304058226749880719906500497031571708035907940640189840620258561676691560480 : Int) * 3) * (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 : Int) = (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011 : Int) * 3 * 30635758120749172103033700568714781464732788242903026631963048486970904595328804995417328970571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH2)) = N3.frac (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011) (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011 : Int) * 91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 = (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011 : Int) * 91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH2)) = q11EdgeS001G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 1 4 q11EdgeS001G036082F04LogH2 q11EdgeS001G036082F04LogH1 q11EdgeS001G036082F04LogH2_exact hBridge32
theorem q11EdgeS001G036082F04LogH0_exact : hsum (q11EdgeS001G036082F04LogY ^ 2) 0 6 = q11EdgeS001G036082F04LogH0 := by
  have hBridge1 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt2 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge6 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge8 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F04LogH0 = N3.frac (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364) (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F04LogH1 = N3.frac (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011) (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713) := rfl
  have hInt19 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4964478253231617450225 : Int) * (31039226965861345502945875248964423624452289733997741756070772308891474117189580680447403652011 : Int) * (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) = (51364522423046349923160671025271645235206302764039778669824960099285149329577342032511703753621179120961047004550825 : Int) * 229725384293162408583409 * 91907274362247516309101101706144344394198364728709079895889145460912713785986414986251986911713 := rfl
  have hBridge23 : ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH1) = N3.frac (51364522423046349923160671025271645235206302764039778669824960099285149329577342032511703753621179120961047004550825) (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 + (51364522423046349923160671025271645235206302764039778669824960099285149329577342032511703753621179120961047004550825 : Int) * 1) * (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) = (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364 : Int) * 1 * 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH1)) = N3.frac (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364) (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364 : Int) * 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 = (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364 : Int) * 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F04LogY ^ 2) * q11EdgeS001G036082F04LogH1)) = q11EdgeS001G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 0 5 q11EdgeS001G036082F04LogH1 q11EdgeS001G036082F04LogH0 q11EdgeS001G036082F04LogH1_exact hBridge32
theorem q11EdgeS001G036082F04LogP0_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F04LogP0 := by
  have hBridge1 : q11EdgeS001G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082F04LogP1_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F04LogP1 := by
  have hBridge1 : q11EdgeS001G036082F04LogP1 = N3.frac (4964478253231617450225) (229725384293162408583409) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4964478253231617450225 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 1 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP0 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4964478253231617450225 : Int) * 229725384293162408583409 = (4964478253231617450225 : Int) * 229725384293162408583409 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP0 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 0 q11EdgeS001G036082F04LogP0 q11EdgeS001G036082F04LogP1 q11EdgeS001G036082F04LogP0_exact hBridge19
theorem q11EdgeS001G036082F04LogP2_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F04LogP2 := by
  have hBridge1 : q11EdgeS001G036082F04LogP2 = N3.frac (24646044326809651598368291557098730352550625) (52773752188641149858321254914537638918110061281) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP1 = N3.frac (4964478253231617450225) (229725384293162408583409) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52773752188641149858321254914537638918110061281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964478253231617450225 : Int) * (4964478253231617450225 : Int) * (52773752188641149858321254914537638918110061281 : Int) = (24646044326809651598368291557098730352550625 : Int) * 229725384293162408583409 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP1 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (24646044326809651598368291557098730352550625) (52773752188641149858321254914537638918110061281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52773752188641149858321254914537638918110061281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52773752188641149858321254914537638918110061281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24646044326809651598368291557098730352550625 : Int) * 52773752188641149858321254914537638918110061281 = (24646044326809651598368291557098730352550625 : Int) * 52773752188641149858321254914537638918110061281 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP1 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 1 q11EdgeS001G036082F04LogP1 q11EdgeS001G036082F04LogP2 q11EdgeS001G036082F04LogP1_exact hBridge19
theorem q11EdgeS001G036082F04LogP3_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F04LogP3 := by
  have hBridge1 : q11EdgeS001G036082F04LogP3 = N3.frac (122354751088628994175714051832114814070093203816900716087730140625) (12123470502127708891010387611581308808937211822344406661741197389886929) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP2 = N3.frac (24646044326809651598368291557098730352550625) (52773752188641149858321254914537638918110061281) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (52773752188641149858321254914537638918110061281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12123470502127708891010387611581308808937211822344406661741197389886929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24646044326809651598368291557098730352550625 : Int) * (4964478253231617450225 : Int) * (12123470502127708891010387611581308808937211822344406661741197389886929 : Int) = (122354751088628994175714051832114814070093203816900716087730140625 : Int) * 52773752188641149858321254914537638918110061281 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP2 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (122354751088628994175714051832114814070093203816900716087730140625) (12123470502127708891010387611581308808937211822344406661741197389886929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12123470502127708891010387611581308808937211822344406661741197389886929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12123470502127708891010387611581308808937211822344406661741197389886929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122354751088628994175714051832114814070093203816900716087730140625 : Int) * 12123470502127708891010387611581308808937211822344406661741197389886929 = (122354751088628994175714051832114814070093203816900716087730140625 : Int) * 12123470502127708891010387611581308808937211822344406661741197389886929 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP2 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 2 q11EdgeS001G036082F04LogP2 q11EdgeS001G036082F04LogP3 q11EdgeS001G036082F04LogP2_exact hBridge19
theorem q11EdgeS001G036082F04LogP4_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F04LogP4 := by
  have hBridge1 : q11EdgeS001G036082F04LogP4 = N3.frac (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625) (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP3 = N3.frac (122354751088628994175714051832114814070093203816900716087730140625) (12123470502127708891010387611581308808937211822344406661741197389886929) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (12123470502127708891010387611581308808937211822344406661741197389886929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122354751088628994175714051832114814070093203816900716087730140625 : Int) * (4964478253231617450225 : Int) * (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 : Int) = (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625 : Int) * 12123470502127708891010387611581308808937211822344406661741197389886929 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP3 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625) (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625 : Int) * 2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 = (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625 : Int) * 2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP3 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 3 q11EdgeS001G036082F04LogP3 q11EdgeS001G036082F04LogP4 q11EdgeS001G036082F04LogP3_exact hBridge19
theorem q11EdgeS001G036082F04LogP5_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F04LogP5 := by
  have hBridge1 : q11EdgeS001G036082F04LogP5 = N3.frac (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625) (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP4 = N3.frac (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625) (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607427500959066212640658861689034065754174051036465141173835304887661020704443187890625 : Int) * (4964478253231617450225 : Int) * (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 : Int) = (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625 : Int) * 2785068920068106554821245506246798314975708022082093330178458953360991326848073181401575360961 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP4 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625) (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625 : Int) * 639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 = (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625 : Int) * 639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP4 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 4 q11EdgeS001G036082F04LogP4 q11EdgeS001G036082F04LogP5 q11EdgeS001G036082F04LogP4_exact hBridge19
theorem q11EdgeS001G036082F04LogP6_exact : (q11EdgeS001G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F04LogP6 := by
  have hBridge1 : q11EdgeS001G036082F04LogP6 = N3.frac (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625) (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041) := rfl
  have hBridge2 : q11EdgeS001G036082F04LogP5 = N3.frac (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625) (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049) := rfl
  have hBridge3 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hInt4 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge8 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge10 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge9.trans hBridge8
  have hInt11 : (639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3015560618926111664810307280715721537721234127500590088702005338214196142125156472436684819585722158681640625 : Int) * (4964478253231617450225 : Int) * (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 : Int) = (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625 : Int) * 639801027945588597137187590480814460890545931907248753199251767399839907343395591424857331026718508525107633850896049 * 229725384293162408583409 := rfl
  have hBridge15 : (q11EdgeS001G036082F04LogP5 * (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625) (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625 : Int) * 146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 = (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625 : Int) * 146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 := rfl
  have hBridge19 : (q11EdgeS001G036082F04LogP5 * (q11EdgeS001G036082F04LogY ^ 2)) = q11EdgeS001G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04LogY ^ 2) 5 q11EdgeS001G036082F04LogP5 q11EdgeS001G036082F04LogP6 q11EdgeS001G036082F04LogP5_exact hBridge19
def q11EdgeS001G036082F04LogPositive : QI := ⟨((1061778354063 : Rat) / 274877906944), ((2123556708161 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082F04LogPositive_exact : logPos q11EdgeS001G036082F04LogArgument q11EdgeS001G036082F04LogK = q11EdgeS001G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082F04LogArgument q11EdgeS001G036082F04LogK q11EdgeS001G036082F04LogDown q11EdgeS001G036082F04LogUp q11EdgeS001G036082F04LogY q11EdgeS001G036082F04LogH0 q11EdgeS001G036082F04LogP6 q11EdgeS001G036082F04LogPositive
    q11EdgeS001G036082F04LogDown_exact q11EdgeS001G036082F04LogUp_exact q11EdgeS001G036082F04LogY_exact q11EdgeS001G036082F04LogH0_exact q11EdgeS001G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04LogDown = N3.frac (204418853209) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G036082F04LogUp = N3.frac (817675412837) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082F04LogY = N3.frac (-70459053735) (479296760153) := rfl
  have hBridge7 : q11EdgeS001G036082F04LogH0 = N3.frac (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364) (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539) := rfl
  have hBridge8 : q11EdgeS001G036082F04LogP6 = N3.frac (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625) (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204418853209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204418853208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479296760153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479296760152 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70459053735 : Int) * 1 < (0 : Int) * 479296760153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70459053734 rfl
  have hBridge16 : q11EdgeS001G036082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082F04LogY) = N3.frac (70459053735) (479296760153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70459053735) (479296760153))
  have hInt18 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70459053735 : Int) * (7089175829824520918432224166314230715031211553743776063861594401497524130106928847705942345047524772897145019364407364 : Int) * (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) = (-499496620730469135012447634489899958845571607067385558105430871537889217152663230976334623168515459102303612547484394006505704540 : Int) * 479296760153 * 7037811307401474568509063495288959069796005250979736285191769441398238980777351505673430641293903593776183972359856539 := rfl
  have hBridge22 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0) = N3.frac (-499496620730469135012447634489899958845571607067385558105430871537889217152663230976334623168515459102303612547484394006505704540) (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-499496620730469135012447634489899958845571607067385558105430871537889217152663230976334623168515459102303612547484394006505704540 : Int) * (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) = (-998993241460938270024895268979799917691143214134771116210861743075778434305326461952669246337030918204607225094968788013011409080 : Int) * 1 * 3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) = N3.frac (-998993241460938270024895268979799917691143214134771116210861743075778434305326461952669246337030918204607225094968788013011409080) (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70446336603777739309482537312138689489089108043498811530942061208708966994456441619704592174519951869909402545685804295152301990719437087027626899969273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70459053735 : Int) * (14970685113960358035354984726837759079878914737936217145480385727582351659738347376971176161223486556739629140382952574082275390625 : Int) * (70446336603777739309482537312138689489089108043498811530942061208708966994456441619704592174519951869909402545685804295152301990719437087027626899969273 : Int) = (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 479296760153 * 146978537015960681950031443930027564901116566307746325858444929509573344037401212522242392497326428448668125762084394339643334239843405051041 := rfl
  have hBridge32 : ((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) = N3.frac (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375) (70446336603777739309482537312138689489089108043498811530942061208708966994456441619704592174519951869909402545685804295152301990719437087027626899969273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479296760153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70459053735 : Int) * (-70459053735 : Int) * (229725384293162408583409 : Int) = (4964478253231617450225 : Int) * 479296760153 * 479296760153 := rfl
  have hBridge37 : (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) = N3.frac (4964478253231617450225) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082F04LogY ^ 2) = (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogY) := pow_two q11EdgeS001G036082F04LogY
  have hBridge39 : (q11EdgeS001G036082F04LogY ^ 2) = N3.frac (4964478253231617450225) (229725384293162408583409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229725384293162408583409 - (4964478253231617450225 : Int) * 1) * (229725384293162408583409 : Int) = (224760906039930791133184 : Int) * 1 * 229725384293162408583409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2)) = N3.frac (224760906039930791133184) (229725384293162408583409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (70446336603777739309482537312138689489089108043498811530942061208708966994456441619704592174519951869909402545685804295152301990719437087027626899969273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229725384293162408583409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (68923956710213236620772416638745694509288578837251474296797674005286710231203655410387431503119070804072710781748343918091443466831203150167687401832448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224760906039930791133184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 229725384293162408583409 * (68923956710213236620772416638745694509288578837251474296797674005286710231203655410387431503119070804072710781748343918091443466831203150167687401832448 : Int) = (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 70446336603777739309482537312138689489089108043498811530942061208708966994456441619704592174519951869909402545685804295152301990719437087027626899969273 * (224760906039930791133184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))) = N3.frac (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375) (68923956710213236620772416638745694509288578837251474296797674005286710231203655410387431503119070804072710781748343918091443466831203150167687401832448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68923956710213236620772416638745694509288578837251474296797674005286710231203655410387431503119070804072710781748343918091443466831203150167687401832448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * (34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 : Int) = (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 1 * 68923956710213236620772416638745694509288578837251474296797674005286710231203655410387431503119070804072710781748343918091443466831203150167687401832448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2)))) = N3.frac (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375) (34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G036082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G036082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817675412837 : Int) * 274877906944 - (204418853209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817675412836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204418853209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (817675412836 : Int) = (1 : Int) * 1099511627776 * (204418853209 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) / q11EdgeS001G036082F04LogDown) = N3.frac (1) (817675412836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-998993241460938270024895268979799917691143214134771116210861743075778434305326461952669246337030918204607225094968788013011409080 : Int) * 34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 - (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467) * (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) = (-112267313050866943200390912023208467653603826711813437046273835795430926955955108072849959721900361230585368962103300710091330745785722410307211786033485 : Int) * 3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 * 34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) = N3.frac (-112267313050866943200390912023208467653603826711813437046273835795430926955955108072849959721900361230585368962103300710091330745785722410307211786033485) (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-112267313050866943200390912023208467653603826711813437046273835795430926955955108072849959721900361230585368962103300710091330745785722410307211786033485 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) * (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Int) = (698227602839896199677890346780091256282524790067259464417714800805057218856489688576849795760704055280660312835190156409820729193796771195964587812588807127277572617039 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogK : Rat) * L2.lo)) = N3.frac (698227602839896199677890346780091256282524790067259464417714800805057218856489688576849795760704055280660312835190156409820729193796771195964587812588807127277572617039) (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-998993241460938270024895268979799917691143214134771116210861743075778434305326461952669246337030918204607225094968788013011409080 : Int) * 34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 + (1054820306894297465472915898668365963636172610813731366856030810368251987231170653874108402689796662645367656006214313895219610059114990234375 : Int) * 3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467) * (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) = (-112267313027660896448716367782804317882899775511817639608371745724598249127853564353764205336669976371409842383905212277954615840090890989006682000877235 : Int) * 3373200158205675909941217772908160060705049915416363230546750723563526537726217422109331704824925088367248392963764940978571690467 * 34461978355106618310386208319372847254644289418625737148398837002643355115601827705193715751559535402036355390874171959045721733415601575083843700916224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) = N3.frac (-112267313027660896448716367782804317882899775511817639608371745724598249127853564353764205336669976371409842383905212277954615840090890989006682000877235) (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817675412836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-112267313027660896448716367782804317882899775511817639608371745724598249127853564353764205336669976371409842383905212277954615840090890989006682000877235 : Int) * 817675412836 + (1 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) * (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) = (-112267313027197287349120994852411595591154031439105269557531398643047682646036934495909414487718136147133395066779220537625402178185792248291571601925811 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 * 817675412836 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) / q11EdgeS001G036082F04LogDown)) = N3.frac (-112267313027197287349120994852411595591154031439105269557531398643047682646036934495909414487718136147133395066779220537625402178185792248291571601925811) (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-112267313027197287349120994852411595591154031439105269557531398643047682646036934495909414487718136147133395066779220537625402178185792248291571601925811 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464) * (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Int) = (698227602851182771110740425239942477782413822918376968255085177513093900490301876162258486533624637914629981764732225610813469836057144078479855098180458902616476847281 : Int) * 379081761906172801414248291513101319801087183604883108632387207029076906271620104757130873267154889422399909299615891549502939067571617325922280710078464 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) / q11EdgeS001G036082F04LogDown)) + ((q11EdgeS001G036082F04LogK : Rat) * L2.hi)) = N3.frac (698227602851182771110740425239942477782413822918376968255085177513093900490301876162258486533624637914629981764732225610813469836057144078479855098180458902616476847281) (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247113416252 : Int) * 180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 ≤ (698227602839896199677890346780091256282524790067259464417714800805057218856489688576849795760704055280660312835190156409820729193796771195964587812588807127277572617039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122724560814910780738103080449070957952576966899532078585628340170628556873437537006048333246056219148811803966336838589919629650644873478544579407074279538595163275264 rfl
  have hInt115 : (698227602839896199677890346780091256282524790067259464417714800805057218856489688576849795760704055280660312835190156409820729193796771195964587812588807127277572617039 : Int) * 1099511627776 < ((4247113416252 : Int)+1) * 180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58035709259062303432356805869660979361021276625440412026586323825627749904335416388427066375504301701560467237474755204666046097975930986712245424925720461404836724735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogK : Rat) * L2.lo))) = N3.frac (4247113416252) 1099511627776 := root129_rdn_cert (4247113416252 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247113416322 : Int)-1) * 180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 < (698227602851182771110740425239942477782413822918376968255085177513093900490301876162258486533624637914629981764732225610813469836057144078479855098180458902616476847281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59982453853858419336702538581485996816843068549459499998544648739264921507272370738187152808688557805737052358100845494602287070900107728421780738513123792148869677055 rfl
  have hInt119 : (698227602851182771110740425239942477782413822918376968255085177513093900490301876162258486533624637914629981764732225610813469836057144078479855098180458902616476847281 : Int) * 1099511627776 ≤ (4247113416322 : Int) * 180760270073973084170459886318731937313598243524972490612214663996256306777772953394475399621560520850372271203811593794585675748620804465256824832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120777816220114664833757347737245940496755174975512990613670015256991385270500582656288246812871963044635218845710748299983388677720696736835044093486876207851130322944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) / q11EdgeS001G036082F04LogDown)) + ((q11EdgeS001G036082F04LogK : Rat) * L2.hi))) = N3.frac (4247113416322) 1099511627776 := root129_rup_cert (4247113416322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082F04LogPositive.lo = N3.frac (1061778354063) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G036082F04LogPositive.hi = N3.frac (2123556708161) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247113416252 : Int) * 274877906944 = (1061778354063 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogK : Rat) * L2.lo))) = q11EdgeS001G036082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247113416322 : Int) * 549755813888 = (2123556708161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082F04LogY * q11EdgeS001G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F04LogY) * q11EdgeS001G036082F04LogP6) / ((1 : Rat) - (q11EdgeS001G036082F04LogY ^ 2))))) + ((q11EdgeS001G036082F04LogUp - q11EdgeS001G036082F04LogDown) / q11EdgeS001G036082F04LogDown)) + ((q11EdgeS001G036082F04LogK : Rat) * L2.hi))) = q11EdgeS001G036082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082F04LogValue : QI := ⟨((1061778354063 : Rat) / 274877906944), ((2123556708161 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082F04LogValue_exact : logI q11EdgeS001G036082F04LogArgument = q11EdgeS001G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082F04LogArgument q11EdgeS001G036082F04LogK q11EdgeS001G036082F04LogPositive q11EdgeS001G036082F04LogValue q11EdgeS001G036082F04LogK_exact q11EdgeS001G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04LogArgument = N3.frac (18281557694463122579792089514794554064361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (18281557694463122579792089514794554064361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18281557694463122579792089514794554064360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F04LogPositive.lo = N3.frac (1061778354063) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G036082F04LogPositive.hi = N3.frac (2123556708161) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G036082F04LogValue.lo = N3.frac (1061778354063) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G036082F04LogValue.hi = N3.frac (2123556708161) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061778354063 : Int) * 274877906944 = (1061778354063 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G036082F04LogPositive.lo = q11EdgeS001G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123556708161 : Int) * 549755813888 = (2123556708161 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G036082F04LogPositive.hi = q11EdgeS001G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082F04AtanMagnitude : Rat := ((135183781565374471981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082F04AtanReduced : Rat := ((2627336321875000000 : Rat) / 135183781565374471981)
def q11EdgeS001G036082F04AtanRatio : Rat := ((2627336321875000000 : Rat) / 135183781565374471981)
def q11EdgeS001G036082F04AtanDown : Rat := ((10684664989 : Rat) / 549755813888)
def q11EdgeS001G036082F04AtanUp : Rat := ((21369329979 : Rat) / 1099511627776)
def q11EdgeS001G036082F04AtanIndex : Nat := 0
theorem q11EdgeS001G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082F04AtanArgument = q11EdgeS001G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082F04AtanArgument = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (135183781565374471981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135183781565374471981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082F04AtanMagnitude = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135183781565374471981 : Int) * 2627336321875000000 = (135183781565374471981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082F04AtanArgument = q11EdgeS001G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082F04AtanMagnitude = q11EdgeS001G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G036082F04AtanMagnitude = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (135183781565374471981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132556445243499471980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (135183781565374471981 : Int) = (2627336321875000000 : Int) * 1 * (135183781565374471981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082F04AtanMagnitude) = N3.frac (2627336321875000000) (135183781565374471981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082F04AtanReduced = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hInt14 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 135183781565374471981 = (2627336321875000000 : Int) * 135183781565374471981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082F04AtanMagnitude) = q11EdgeS001G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082F04AtanIndex_exact : atIdx q11EdgeS001G036082F04AtanReduced = q11EdgeS001G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G036082F04AtanReduced = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (135183781565374471981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135183781565374471980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 135183781565374471981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114165090990374471980 rfl
  have hBridge13 : q11EdgeS001G036082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082F04AtanIndex]
theorem q11EdgeS001G036082F04AtanRatio_exact : (q11EdgeS001G036082F04AtanReduced - (q11EdgeS001G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082F04AtanReduced * ((q11EdgeS001G036082F04AtanIndex : Rat) / 4)) = q11EdgeS001G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G036082F04AtanReduced = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 135183781565374471981) * (135183781565374471981 : Int) = (2627336321875000000 : Int) * 135183781565374471981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082F04AtanReduced - ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (135183781565374471981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 135183781565374471981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082F04AtanReduced * ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082F04AtanReduced * ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (135183781565374471981 : Int) = (2627336321875000000 : Int) * 135183781565374471981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F04AtanReduced - ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F04AtanReduced * ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (135183781565374471981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082F04AtanRatio = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hInt35 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135183781565374471981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 135183781565374471981 = (2627336321875000000 : Int) * 135183781565374471981 := rfl
  have hBridge38 : ((q11EdgeS001G036082F04AtanReduced - ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F04AtanReduced * ((q11EdgeS001G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082F04AtanDown_exact : rdn q11EdgeS001G036082F04AtanRatio = q11EdgeS001G036082F04AtanDown := by
  have hBridge1 : q11EdgeS001G036082F04AtanRatio = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hInt2 : 0 < (135183781565374471981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21369329978 : Int) * 135183781565374471981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35429455500495653582 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((21369329978 : Int)+1) * 135183781565374471981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99754326064878818398 rfl
  have hBridge5 : (rdn q11EdgeS001G036082F04AtanRatio) = N3.frac (21369329978) 1099511627776 := root129_rdn_cert (21369329978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21369329978 : Int) * 549755813888 = (10684664989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082F04AtanRatio) = q11EdgeS001G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082F04AtanUp_exact : rup q11EdgeS001G036082F04AtanRatio = q11EdgeS001G036082F04AtanUp := by
  have hBridge1 : q11EdgeS001G036082F04AtanRatio = N3.frac (2627336321875000000) (135183781565374471981) := rfl
  have hInt2 : 0 < (135183781565374471981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21369329979 : Int)-1) * 135183781565374471981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35429455500495653581 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (21369329979 : Int) * 135183781565374471981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99754326064878818399 rfl
  have hBridge5 : (rup q11EdgeS001G036082F04AtanRatio) = N3.frac (21369329979) 1099511627776 := root129_rup_cert (21369329979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F04AtanUp = N3.frac (21369329979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21369329979 : Int) * 1099511627776 = (21369329979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082F04AtanRatio) = q11EdgeS001G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082F04AtanH0 : Rat := ((8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G036082F04AtanH1 : Rat := ((9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G036082F04AtanH2 : Rat := ((19126480527908813645578538582537325308040320047189666625457970733656381117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G036082F04AtanH3 : Rat := ((9040385442781973540718739793741048235467497631599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G036082F04AtanH4 : Rat := ((3323518545346885769110895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F04AtanP1 : Rat := ((114162065927162370121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G036082F04AtanP2 : Rat := ((13032977296757767386245380298390193554641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G036082F04AtanP3 : Rat := ((1487871613379670649798540390222202724689956950649887479281561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G036082F04AtanP4 : Rat := ((169858497217803401897744819639267351263997662308178777902435226736119379052638881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G036082F04AtanP5 : Rat := ((19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G036082F04AtanP6 : Rat := ((2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G036082F04AtanH6_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 6 0 = q11EdgeS001G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082F04AtanH5_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 5 1 = q11EdgeS001G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-114162065927162370121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH6)) = q11EdgeS001G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 5 0 q11EdgeS001G036082F04AtanH6 q11EdgeS001G036082F04AtanH5 q11EdgeS001G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29ecfb0a8bcd19ae : q11EdgeS001G036082F04AtanH4 = N3.frac (3323518545346885769110895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanH4_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 4 2 = q11EdgeS001G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH4 = N3.frac (3323518545346885769110895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29ecfb0a8bcd19ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-114162065927162370121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-114162065927162370121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH5) = N3.frac (-114162065927162370121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-114162065927162370121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323518545346885769110895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH5)) = N3.frac (3323518545346885769110895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323518545346885769110895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323518545346885769110895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH5)) = q11EdgeS001G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 4 1 q11EdgeS001G036082F04AtanH5 q11EdgeS001G036082F04AtanH4 q11EdgeS001G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98fe9f7b703f5486 : q11EdgeS001G036082F04AtanH3 = N3.frac (9040385442781973540718739793741048235467497631599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanH3_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 3 3 = q11EdgeS001G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH3 = N3.frac (9040385442781973540718739793741048235467497631599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_98fe9f7b703f5486
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH4 = N3.frac (3323518545346885769110895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29ecfb0a8bcd19ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-114162065927162370121 : Int) * (3323518545346885769110895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-379419743284037952365729812993278379083568295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH4) = N3.frac (-379419743284037952365729812993278379083568295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-379419743284037952365729812993278379083568295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040385442781973540718739793741048235467497631599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH4)) = N3.frac (9040385442781973540718739793741048235467497631599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040385442781973540718739793741048235467497631599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040385442781973540718739793741048235467497631599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH4)) = q11EdgeS001G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 3 2 q11EdgeS001G036082F04AtanH4 q11EdgeS001G036082F04AtanH3 q11EdgeS001G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b13abce57a38dcb : q11EdgeS001G036082F04AtanH2 = N3.frac (19126480527908813645578538582537325308040320047189666625457970733656381117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanH2_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 2 4 = q11EdgeS001G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH2 = N3.frac (19126480527908813645578538582537325308040320047189666625457970733656381117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b13abce57a38dcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH3 = N3.frac (9040385442781973540718739793741048235467497631599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_98fe9f7b703f5486
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-114162065927162370121 : Int) * (9040385442781973540718739793741048235467497631599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1032069078925834638120933538917849230830804733328981090509282943053479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH3) = N3.frac (-1032069078925834638120933538917849230830804733328981090509282943053479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1032069078925834638120933538917849230830804733328981090509282943053479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126480527908813645578538582537325308040320047189666625457970733656381117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH3)) = N3.frac (19126480527908813645578538582537325308040320047189666625457970733656381117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126480527908813645578538582537325308040320047189666625457970733656381117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126480527908813645578538582537325308040320047189666625457970733656381117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH3)) = q11EdgeS001G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 2 3 q11EdgeS001G036082F04AtanH3 q11EdgeS001G036082F04AtanH2 q11EdgeS001G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c55453a17ea0bafa : q11EdgeS001G036082F04AtanH1 = N3.frac (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanH1_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 1 5 = q11EdgeS001G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH1 = N3.frac (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c55453a17ea0bafa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH2 = N3.frac (19126480527908813645578538582537325308040320047189666625457970733656381117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b13abce57a38dcb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114162065927162370121 : Int) * (19126480527908813645578538582537325308040320047189666625457970733656381117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2183518530981713315808515031664538301179394354398729341407625383343241611231630145833389405157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH2) = N3.frac (-2183518530981713315808515031664538301179394354398729341407625383343241611231630145833389405157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2183518530981713315808515031664538301179394354398729341407625383343241611231630145833389405157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH2)) = N3.frac (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH2)) = q11EdgeS001G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 1 4 q11EdgeS001G036082F04AtanH2 q11EdgeS001G036082F04AtanH1 q11EdgeS001G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29fc98ae6bc48da5 : q11EdgeS001G036082F04AtanH0 = N3.frac (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanH0_exact : hsum (-q11EdgeS001G036082F04AtanDown ^ 2) 0 6 = q11EdgeS001G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge8 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (-114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F04AtanH0 = N3.frac (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29fc98ae6bc48da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F04AtanH1 = N3.frac (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c55453a17ea0bafa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-114162065927162370121 : Int) * (9634789241190311822489855823350494416253991399871905760068096503658312161813142726403077588765723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1099927444547083084127676010908709417987743520972844509686355237782801283495996568875058038828245001286680499684162483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH1) = N3.frac (-1099927444547083084127676010908709417987743520972844509686355237782801283495996568875058038828245001286680499684162483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1099927444547083084127676010908709417987743520972844509686355237782801283495996568875058038828245001286680499684162483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH1)) = N3.frac (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F04AtanDown ^ 2)) * q11EdgeS001G036082F04AtanH1)) = q11EdgeS001G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F04AtanDown ^ 2) 0 5 q11EdgeS001G036082F04AtanH1 q11EdgeS001G036082F04AtanH0 q11EdgeS001G036082F04AtanH1_exact hBridge33
theorem q11EdgeS001G036082F04AtanP0_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ab73781c76a894b : q11EdgeS001G036082F04AtanP1 = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP1_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP1 = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ab73781c76a894b
  have hBridge2 : q11EdgeS001G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP0 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114162065927162370121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (114162065927162370121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP0 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 0 q11EdgeS001G036082F04AtanP0 q11EdgeS001G036082F04AtanP1 q11EdgeS001G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e585cd38d8a7e60b : q11EdgeS001G036082F04AtanP2 = N3.frac (13032977296757767386245380298390193554641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP2_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP2 = N3.frac (13032977296757767386245380298390193554641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e585cd38d8a7e60b
  have hBridge2 : q11EdgeS001G036082F04AtanP1 = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ab73781c76a894b
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114162065927162370121 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13032977296757767386245380298390193554641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP1 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (13032977296757767386245380298390193554641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13032977296757767386245380298390193554641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13032977296757767386245380298390193554641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP1 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 1 q11EdgeS001G036082F04AtanP1 q11EdgeS001G036082F04AtanP2 q11EdgeS001G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8bd694e49fca4c6e : q11EdgeS001G036082F04AtanP3 = N3.frac (1487871613379670649798540390222202724689956950649887479281561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP3_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP3 = N3.frac (1487871613379670649798540390222202724689956950649887479281561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bd694e49fca4c6e
  have hBridge2 : q11EdgeS001G036082F04AtanP2 = N3.frac (13032977296757767386245380298390193554641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e585cd38d8a7e60b
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13032977296757767386245380298390193554641 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1487871613379670649798540390222202724689956950649887479281561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP2 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (1487871613379670649798540390222202724689956950649887479281561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1487871613379670649798540390222202724689956950649887479281561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1487871613379670649798540390222202724689956950649887479281561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP2 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 2 q11EdgeS001G036082F04AtanP2 q11EdgeS001G036082F04AtanP3 q11EdgeS001G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af4cf21fd6d7aa3e : q11EdgeS001G036082F04AtanP4 = N3.frac (169858497217803401897744819639267351263997662308178777902435226736119379052638881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP4_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP4 = N3.frac (169858497217803401897744819639267351263997662308178777902435226736119379052638881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af4cf21fd6d7aa3e
  have hBridge2 : q11EdgeS001G036082F04AtanP3 = N3.frac (1487871613379670649798540390222202724689956950649887479281561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bd694e49fca4c6e
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1487871613379670649798540390222202724689956950649887479281561 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (169858497217803401897744819639267351263997662308178777902435226736119379052638881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP3 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (169858497217803401897744819639267351263997662308178777902435226736119379052638881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169858497217803401897744819639267351263997662308178777902435226736119379052638881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (169858497217803401897744819639267351263997662308178777902435226736119379052638881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP3 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 3 q11EdgeS001G036082F04AtanP3 q11EdgeS001G036082F04AtanP4 q11EdgeS001G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f13d0958cf054faf : q11EdgeS001G036082F04AtanP5 = N3.frac (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP5_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP5 = N3.frac (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f13d0958cf054faf
  have hBridge2 : q11EdgeS001G036082F04AtanP4 = N3.frac (169858497217803401897744819639267351263997662308178777902435226736119379052638881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af4cf21fd6d7aa3e
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169858497217803401897744819639267351263997662308178777902435226736119379052638881 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP4 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP4 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 4 q11EdgeS001G036082F04AtanP4 q11EdgeS001G036082F04AtanP5 q11EdgeS001G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ccdf978ef4a9d888 : q11EdgeS001G036082F04AtanP6 = N3.frac (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanP6_exact : (q11EdgeS001G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G036082F04AtanP6 = N3.frac (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ccdf978ef4a9d888
  have hBridge2 : q11EdgeS001G036082F04AtanP5 = N3.frac (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f13d0958cf054faf
  have hBridge3 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10684664989 : Int) * (10684664989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (114162065927162370121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F04AtanDown ^ 2) = (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanDown) := pow_two q11EdgeS001G036082F04AtanDown
  have hBridge10 : (q11EdgeS001G036082F04AtanDown ^ 2) = N3.frac (114162065927162370121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19391396957667597990321353914001112168971118922176273437572797255953704117509468874692729527477274601 : Int) * (114162065927162370121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F04AtanP5 * (q11EdgeS001G036082F04AtanDown ^ 2)) = N3.frac (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F04AtanP5 * (q11EdgeS001G036082F04AtanDown ^ 2)) = q11EdgeS001G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F04AtanDown ^ 2) 5 q11EdgeS001G036082F04AtanP5 q11EdgeS001G036082F04AtanP6 q11EdgeS001G036082F04AtanP5_exact hBridge19
def q11EdgeS001G036082F04AtanSeries : QI := ⟨((366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Rat) / (45045 * 2 ^ 507)), ((366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G036082F04AtanShifted : QI := ⟨((366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Rat) / (45045 * 2 ^ 507)), ((366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G036082F04AtanPositive : QI := ⟨((558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G036082F04AtanValue : QI := ⟨((852871093103 : Rat) / 549755813888), ((53304443319 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_80538773d6e7cc46 : q11EdgeS001G036082F04AtanSeries.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_095aac3413059713 : q11EdgeS001G036082F04AtanSeries.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanSeries_exact : atser q11EdgeS001G036082F04AtanRatio = q11EdgeS001G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082F04AtanRatio q11EdgeS001G036082F04AtanDown q11EdgeS001G036082F04AtanUp q11EdgeS001G036082F04AtanH0 q11EdgeS001G036082F04AtanP6 q11EdgeS001G036082F04AtanSeries
    q11EdgeS001G036082F04AtanDown_exact q11EdgeS001G036082F04AtanUp_exact q11EdgeS001G036082F04AtanH0_exact q11EdgeS001G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04AtanDown = N3.frac (10684664989) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082F04AtanUp = N3.frac (21369329979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082F04AtanH0 = N3.frac (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29fc98ae6bc48da5
  have hBridge7 : q11EdgeS001G036082F04AtanP6 = N3.frac (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ccdf978ef4a9d888
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10684664989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10684664989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10684664989 : Int) * (8736688966667892627030872256596939087996495237097444608574527190087748458763725428618352626644450647503991142630755353677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (93348594721939020342447995822192739358081742814520320390603059865159113795191487310367530952764150384524274399432937082056954314553 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) = N3.frac (93348594721939020342447995822192739358081742814520320390603059865159113795191487310367530952764150384524274399432937082056954314553) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10684664989 : Int) * (2213761937901024133393174633209562290849303026329455323520263750297379243759725011627384100863269773324841378028714596721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) = N3.frac (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat)) = N3.frac (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((93348594721939020342447995822192739358081742814520320390603059865159113795191487310367530952764150384524274399432937082056954314553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) - ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat))) = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((93348594721939020342447995822192739358081742814520320390603059865159113795191487310367530952764150384524274399432937082056954314553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23653304671871864705310118775017126909052183120474076474656630324848246344254830560002728816149023223105898795801920688258122901069 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (366767460748305425800886371274886137303621614478887818549265354741996212019611265819256408377553576163213106848613465219144411564924720314428883998433486901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) + ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat))) = N3.frac (366767460748305425800886371274886137303621614478887818549265354741996212019611265819256408377553576163213106848613465219144411564924720314428883998433486901) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21369329979 : Int) * 549755813888 - (10684664989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G036082F04AtanUp - q11EdgeS001G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((366767460748305425800886371274886137303621614478887818549265354741996212019611265819256408377553576163213106848613465219144411564924720314428883998433486901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) + ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F04AtanUp - q11EdgeS001G036082F04AtanDown)) = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082F04AtanSeries.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80538773d6e7cc46
  have hBridge52 : q11EdgeS001G036082F04AtanSeries.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_095aac3413059713
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) - ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat))) = q11EdgeS001G036082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanH0) + ((q11EdgeS001G036082F04AtanDown * q11EdgeS001G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F04AtanUp - q11EdgeS001G036082F04AtanDown)) = q11EdgeS001G036082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0483f561d2ba1fef : q11EdgeS001G036082F04AtanShifted.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00d2ec5b7ac74f97 : q11EdgeS001G036082F04AtanShifted.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanShifted_exact : atanS q11EdgeS001G036082F04AtanReduced = q11EdgeS001G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082F04AtanReduced q11EdgeS001G036082F04AtanRatio q11EdgeS001G036082F04AtanIndex q11EdgeS001G036082F04AtanSeries q11EdgeS001G036082F04AtanShifted
    q11EdgeS001G036082F04AtanIndex_exact q11EdgeS001G036082F04AtanRatio_exact q11EdgeS001G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04AtanSeries.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80538773d6e7cc46
  have hBridge5 : q11EdgeS001G036082F04AtanSeries.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_095aac3413059713
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082F04AtanSeries.lo) = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082F04AtanSeries.hi) = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082F04AtanShifted.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0483f561d2ba1fef
  have hBridge17 : q11EdgeS001G036082F04AtanShifted.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00d2ec5b7ac74f97
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082F04AtanSeries.lo) = q11EdgeS001G036082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082F04AtanSeries.hi) = q11EdgeS001G036082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5145098cfacdb18 : q11EdgeS001G036082F04AtanPositive.lo = N3.frac (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c110d7d4db557ee : q11EdgeS001G036082F04AtanPositive.hi = N3.frac (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F04AtanPositive_exact : atanP q11EdgeS001G036082F04AtanMagnitude = q11EdgeS001G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082F04AtanMagnitude q11EdgeS001G036082F04AtanReduced q11EdgeS001G036082F04AtanShifted q11EdgeS001G036082F04AtanPositive
    q11EdgeS001G036082F04AtanReduced_exact q11EdgeS001G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04AtanMagnitude = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (135183781565374471981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132556445243499471980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082F04AtanShifted.lo = N3.frac (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0483f561d2ba1fef
  have hBridge24 : q11EdgeS001G036082F04AtanShifted.hi = N3.frac (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00d2ec5b7ac74f97
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (366767460765470851026592410100885166504797539313170729112783863712998497816281782173643168919340586467472749895597645408641941023948823593783564273289668661 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F04AtanShifted.hi) = N3.frac (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (366767460748305425800722453873510065281213815355776949859785623112971326669641895371105210030387890187432287937917552488208287686269813004059255206729078731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F04AtanShifted.lo) = N3.frac (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082F04AtanPositive.lo = N3.frac (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5145098cfacdb18
  have hBridge46 : q11EdgeS001G036082F04AtanPositive.hi = N3.frac (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c110d7d4db557ee
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F04AtanShifted.hi) = q11EdgeS001G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F04AtanShifted.lo) = q11EdgeS001G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082F04AtanValue_exact : atanI q11EdgeS001G036082F04AtanArgument = q11EdgeS001G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082F04AtanArgument q11EdgeS001G036082F04AtanMagnitude q11EdgeS001G036082F04AtanPositive q11EdgeS001G036082F04AtanValue
    q11EdgeS001G036082F04AtanMagnitude_exact q11EdgeS001G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04AtanArgument = N3.frac (135183781565374471981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (135183781565374471981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135183781565374471981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F04AtanPositive.lo = N3.frac (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5145098cfacdb18
  have hBridge10 : q11EdgeS001G036082F04AtanPositive.hi = N3.frac (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c110d7d4db557ee
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705742186206 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262680082024355215061686325529098890224333650462561126935953352332911012067524628678389702915331632167713355643780475950401723899174009139084022936464465742201263275114496 rfl
  have hInt13 : (558467673333434395205284260436378953139588860750574021625205564774092702093889929450328301317911438435277435062058531101922062964716115160509286191164731213429655022757471 : Int) * 1099511627776 < ((1705742186206 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97304976405043492298528835343946040956327094078478554319600504297680655068824407758907419420655557184976318883870753050111438505878255338667889967010734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G036082F04AtanPositive.lo) = N3.frac (1705742186206) 1099511627776 := root129_rdn_cert (1705742186206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705742186208 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262680084006831599966725860981166715256212383221530072196394545811011745530018321095285297624447065256760314144156815612517919258542710413351164773222207210190240871350271 rfl
  have hInt17 : (558467673333761799710446268328687977873433998672656870549697854714297198045536654093942265034012966185061127971210087473345882227736737687914735705783997928465204138056097 : Int) * 1099511627776 ≤ (1705742186208 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97304974422567107393489299891878215924448361319509609059159310819579921606330715342011824711540124095929360383494413387995243146509554064400748130252992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G036082F04AtanPositive.hi) = N3.frac (1705742186208) 1099511627776 := root129_rup_cert (1705742186208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082F04AtanValue.lo = N3.frac (852871093103) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G036082F04AtanValue.hi = N3.frac (53304443319) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705742186206 : Int) * 549755813888 = (852871093103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082F04AtanPositive.lo) = q11EdgeS001G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705742186208 : Int) * 34359738368 = (53304443319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082F04AtanPositive.hi) = q11EdgeS001G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082F04 : EV := ⟨⟨((3646064354157 : Rat) / 549755813888), ((7292128708557 : Rat) / 1099511627776)⟩, ⟨((1061778354063 : Rat) / 549755813888), ((2123556708161 : Rat) / 1099511627776)⟩, ⟨((852871093103 : Rat) / 549755813888), ((53304443319 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G036082F04AtU_exact : edge q11EdgeS001G036082F04U q11EdgeS001G036082Y = q11EdgeS001G036082F04 := by
  refine q11Edge082_exact q11EdgeS001G036082F04U q11EdgeS001G036082Y q11EdgeS001G036082F04LogArgument q11EdgeS001G036082F04AtanArgument q11EdgeS001G036082F04LogValue q11EdgeS001G036082F04AtanValue q11EdgeS001G036082F04
    q11EdgeS001G036082F04LogArgument_exact q11EdgeS001G036082F04AtanArgument_exact q11EdgeS001G036082F04LogValue_exact q11EdgeS001G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F04U = N3.frac (135183781565374471981) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (135183781565374471981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135183781565374471981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082F04LogValue.lo = N3.frac (1061778354063) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G036082F04LogValue.hi = N3.frac (2123556708161) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061778354063 : Int) * (549755813888 : Int) = (1061778354063 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) = N3.frac (1061778354063) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123556708161 : Int) * (1099511627776 : Int) = (2123556708161 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) = N3.frac (2123556708161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082F04AtanValue.lo = N3.frac (852871093103) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G036082F04AtanValue.hi = N3.frac (53304443319) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061778354063 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512022540175 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (512022540175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (430978770394464605484508774400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (135183781565374471981 : Int) * (512022540175 : Int) * (430978770394464605484508774400 : Int) = (2768685729102614998752439373467 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (2768685729102614998752439373467) (430978770394464605484508774400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (852871093103 : Int) * (269361731496540378427817984 : Int) = (56019480019668667513203125 : Int) * 3919729082503769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.lo) = N3.frac (56019480019668667513203125) (269361731496540378427817984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (430978770394464605484508774400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (430978770394464605484508774400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2768685729102614998752439373467 : Int) * 269361731496540378427817984 + (56019480019668667513203125 : Int) * 430978770394464605484508774400) * (430978770394464605484508774400 : Int) = (2858316897134084866773564373467 : Int) * 430978770394464605484508774400 * 269361731496540378427817984 := rfl
  have hBridge57 : ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.lo)) = N3.frac (2858316897134084866773564373467) (430978770394464605484508774400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123556708161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024045080385 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024045080385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (135183781565374471981 : Int) * (1024045080385 : Int) * (4309787703944646054845087744000 : Int) = (27686857291972436458482015038537 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (27686857291972436458482015038537) (4309787703944646054845087744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16835108218533773651738624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (53304443319 : Int) * (16835108218533773651738624 : Int) = (3501217501233396932578125 : Int) * 3919729082503769 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.hi) = N3.frac (3501217501233396932578125) (16835108218533773651738624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16835108218533773651738624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((27686857291972436458482015038537 : Int) * 16835108218533773651738624 + (3501217501233396932578125 : Int) * 4309787703944646054845087744000) * (4309787703944646054845087744000 : Int) = (28583168972288186073222015038537 : Int) * 4309787703944646054845087744000 * 16835108218533773651738624 := rfl
  have hBridge77 : ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.hi)) = N3.frac (28583168972288186073222015038537) (4309787703944646054845087744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (430978770394464605484508774400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7292128708314 : Int) * 430978770394464605484508774400 ≤ (2858316897134084866773564373467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200033350987292273951524257792 rfl
  have hInt80 : (2858316897134084866773564373467 : Int) * 1099511627776 < ((7292128708314 : Int)+1) * 430978770394464605484508774400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230945419407172331532984516607 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.lo))) = N3.frac (7292128708314) 1099511627776 := root129_rdn_cert (7292128708314 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4309787703944646054845087744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7292128708557 : Int)-1) * 4309787703944646054845087744000 < (28583168972288186073222015038537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640201914681242765344701939711 rfl
  have hInt84 : (28583168972288186073222015038537 : Int) * 1099511627776 ≤ (7292128708557 : Int) * 4309787703944646054845087744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3669585789263403289500385804288 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.hi))) = N3.frac (7292128708557) 1099511627776 := root129_rup_cert (7292128708557 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082F04.g.lo = N3.frac (3646064354157) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7292128708314 : Int) * 549755813888 = (3646064354157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.lo))) = q11EdgeS001G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082F04.g.hi = N3.frac (7292128708557) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7292128708557 : Int) * 1099511627776 = (7292128708557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F04AtanValue.hi))) = q11EdgeS001G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082F04.l.lo = N3.frac (1061778354063) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061778354063 : Int) * 549755813888 = (1061778354063 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.lo) = q11EdgeS001G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082F04.l.hi = N3.frac (2123556708161) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123556708161 : Int) * 1099511627776 = (2123556708161 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F04LogValue.hi) = q11EdgeS001G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082F04.a.lo = N3.frac (852871093103) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852871093103 : Int) * 549755813888 = (852871093103 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G036082F04AtanValue.lo = q11EdgeS001G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082F04.a.hi = N3.frac (53304443319) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53304443319 : Int) * 34359738368 = (53304443319 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G036082F04AtanValue.hi = q11EdgeS001G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082F04_exact : edge (q11EdgeS001G036082X + frequencyEdge 4) q11EdgeS001G036082Y = q11EdgeS001G036082F04 := by
  rw [q11EdgeS001G036082F04U_exact]
  exact q11EdgeS001G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
