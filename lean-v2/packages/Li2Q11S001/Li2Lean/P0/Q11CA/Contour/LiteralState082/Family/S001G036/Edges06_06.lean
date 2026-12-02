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
def q11EdgeS001G036082P06U : Rat := ((27391231796520824481 : Rat) / 19598645412518845000)
def q11EdgeS001G036082P06LogArgument : Rat := ((757182475478977087387991678892008919361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082P06AtanArgument : Rat := ((27391231796520824481 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082P06U_exact : q11EdgeS001G036082X - pinnedEdge 6 = q11EdgeS001G036082P06U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (32 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (27391231796520824481 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 6) = N3.frac (27391231796520824481) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P06U = N3.frac (27391231796520824481) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27391231796520824481 : Int) * 19598645412518845000 = (27391231796520824481 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 6) = q11EdgeS001G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P06LogArgument_exact : q11EdgeS001G036082P06U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P06LogArgument := by
  have hBridge1 : q11EdgeS001G036082P06U = N3.frac (27391231796520824481) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27391231796520824481 : Int) * (27391231796520824481 : Int) * (384106902005645968101847480134025000000 : Int) = (750279579330733433784476053892008919361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082P06U * q11EdgeS001G036082P06U) = N3.frac (750279579330733433784476053892008919361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06U ^ 2) = (q11EdgeS001G036082P06U * q11EdgeS001G036082P06U) := pow_two q11EdgeS001G036082P06U
  have hBridge8 : (q11EdgeS001G036082P06U ^ 2) = N3.frac (750279579330733433784476053892008919361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((750279579330733433784476053892008919361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P06U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P06LogArgument = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 = (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P06U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P06AtanArgument_exact : q11EdgeS001G036082P06U / q11EdgeS001G036082Y = q11EdgeS001G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P06U = N3.frac (27391231796520824481) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27391231796520824481 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (27391231796520824481 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P06U / q11EdgeS001G036082Y) = N3.frac (27391231796520824481) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P06AtanArgument = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27391231796520824481 : Int) * 2627336321875000000 = (27391231796520824481 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082P06U / q11EdgeS001G036082Y) = q11EdgeS001G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P06LogK : Int := 1
def q11EdgeS001G036082P06LogDown : Rat := ((1083722958101 : Rat) / 1099511627776)
def q11EdgeS001G036082P06LogUp : Rat := ((541861479051 : Rat) / 549755813888)
def q11EdgeS001G036082P06LogY : Rat := ((-15788669675 : Rat) / 2183234585877)
theorem q11EdgeS001G036082P06LogK_exact : logRed q11EdgeS001G036082P06LogArgument = q11EdgeS001G036082P06LogK := by
  have hBridge1 : q11EdgeS001G036082P06LogArgument = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14241334903904247749374360288050594241 : Int) * 757182475478977087387991678892008919361 + (-28073666888976849363973167299098824012 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P06LogArgument.num = (757182475478977087387991678892008919361 : Int) ∧ q11EdgeS001G036082P06LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (14241334903904247749374360288050594241) (-28073666888976849363973167299098824012) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 757182475478977087387991678892008919361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (757182475478977087387991678892008919361 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 757182475478977087387991678892008919361 = 129 := N3.log2 hInt5 hInt6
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
  have hInt21 : (757182475478977087387991678892008919361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P06LogArgument / pow2z (1 : Int)) = N3.frac (757182475478977087387991678892008919361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (768213804011291936203694960268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768213804011291936203694960268049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (757182475478977087387991678892008919361 : Int) * 3 ≤ (4 : Int) * 768213804011291936203694960268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801307789608236482650804804396173241917 rfl
  have hBridge42 : (q11EdgeS001G036082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (768213804011291936203694960268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768213804011291936203694960268049999999 rfl
  have hInt45 : (2 : Int) * 768213804011291936203694960268050000000 ≤ (757182475478977087387991678892008919361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 735119818414347389756585116139926758083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 757182475478977087387991678892008919361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G036082P06LogDown_exact : rdn (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK) = q11EdgeS001G036082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogArgument = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (768213804011291936203694960268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (757182475478977087387991678892008919361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK) = N3.frac (757182475478977087387991678892008919361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (768213804011291936203694960268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083722958101 : Int) * 768213804011291936203694960268050000000 ≤ (757182475478977087387991678892008919361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212145912022052506139017166350781771136 rfl
  have hInt18 : (757182475478977087387991678892008919361 : Int) * 1099511627776 < ((1083722958101 : Int)+1) * 768213804011291936203694960268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556067891989239430064677793917268228863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK)) = N3.frac (1083722958101) 1099511627776 := root129_rdn_cert (1083722958101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P06LogDown = N3.frac (1083722958101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083722958101 : Int) * 1099511627776 = (1083722958101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK)) = q11EdgeS001G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P06LogUp_exact : rup (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK) = q11EdgeS001G036082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogArgument = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (768213804011291936203694960268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (757182475478977087387991678892008919361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (757182475478977087387991678892008919361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK) = N3.frac (757182475478977087387991678892008919361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (768213804011291936203694960268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083722958102 : Int)-1) * 768213804011291936203694960268050000000 < (757182475478977087387991678892008919361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212145912022052506139017166350781771135 rfl
  have hInt18 : (757182475478977087387991678892008919361 : Int) * 1099511627776 ≤ (1083722958102 : Int) * 768213804011291936203694960268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556067891989239430064677793917268228864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK)) = N3.frac (1083722958102) 1099511627776 := root129_rup_cert (1083722958102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P06LogUp = N3.frac (541861479051) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083722958102 : Int) * 549755813888 = (541861479051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P06LogArgument / pow2z q11EdgeS001G036082P06LogK)) = q11EdgeS001G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P06LogY_exact : logCoordinate q11EdgeS001G036082P06LogDown = q11EdgeS001G036082P06LogY := by
  have hBridge1 : q11EdgeS001G036082P06LogDown = N3.frac (1083722958101) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083722958101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15788669675 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P06LogDown - (1 : Rat)) = N3.frac (-15788669675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083722958101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183234585877 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P06LogDown + (1 : Rat)) = N3.frac (2183234585877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15788669675 : Int) * 1099511627776 * (2183234585877 : Int) = (-15788669675 : Int) * 1099511627776 * (2183234585877 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P06LogDown - (1 : Rat)) / (q11EdgeS001G036082P06LogDown + (1 : Rat))) = N3.frac (-15788669675) (2183234585877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P06LogDown = ((q11EdgeS001G036082P06LogDown - (1 : Rat)) / (q11EdgeS001G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P06LogDown = N3.frac (-15788669675) (2183234585877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt23 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15788669675 : Int) * 2183234585877 = (-15788669675 : Int) * 2183234585877 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P06LogDown = q11EdgeS001G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P06LogH0 : Rat := ((189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348 : Rat) / 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973)
def q11EdgeS001G036082P06LogH1 : Rat := ((13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279 : Rat) / 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837)
def q11EdgeS001G036082P06LogH2 : Rat := ((8338911502258416262018533040306612793705355049583165610568833670500744280928 : Rat) / 41692999957524199024107403721263405128431179844663819718265710276884591420265)
def q11EdgeS001G036082P06LogH3 : Rat := ((249926301118275763761490607970444799326318757292551 : Rat) / 1749412944422692802568773453936941620238953845175357)
def q11EdgeS001G036082P06LogH4 : Rat := ((5825987707275069883100116 : Rat) / 52431645826664672566450419)
def q11EdgeS001G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P06LogP1 : Rat := ((249282090106264605625 : Rat) / 4766513256969515687859129)
def q11EdgeS001G036082P06LogP2 : Rat := ((62141560447747825977743678908636781640625 : Rat) / 22719648628866140293100953947233008055051348638641)
def q11EdgeS001G036082P06LogP3 : Rat := ((15490778070879362266590258909609958044811546913660256103515625 : Rat) / 108293506383179737724954295379904948385535532064061869398092753965934003689)
def q11EdgeS001G036082P06LogP4 : Rat := ((3861573534881096986209150642839411402719280784974973301645924387732837066650390625 : Rat) / 516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881)
def q11EdgeS001G036082P06LogP5 : Rat := ((962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625 : Rat) / 2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649)
def q11EdgeS001G036082P06LogP6 : Rat := ((239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625 : Rat) / 11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721)
theorem q11EdgeS001G036082P06LogH6_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 6 0 = q11EdgeS001G036082P06LogH6 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P06LogH5_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 5 1 = q11EdgeS001G036082P06LogH5 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4766513256969515687859129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH6)) = q11EdgeS001G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 5 0 q11EdgeS001G036082P06LogH6 q11EdgeS001G036082P06LogH5 q11EdgeS001G036082P06LogH6_exact hBridge32
theorem q11EdgeS001G036082P06LogH4_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 4 2 = q11EdgeS001G036082P06LogH4 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH4 = N3.frac (5825987707275069883100116) (52431645826664672566450419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (1 : Int) * (52431645826664672566450419 : Int) = (249282090106264605625 : Int) * 4766513256969515687859129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH5) = N3.frac (249282090106264605625) (52431645826664672566450419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52431645826664672566450419 + (249282090106264605625 : Int) * 9) * (52431645826664672566450419 : Int) = (5825987707275069883100116 : Int) * 9 * 52431645826664672566450419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH5)) = N3.frac (5825987707275069883100116) (52431645826664672566450419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5825987707275069883100116 : Int) * 52431645826664672566450419 = (5825987707275069883100116 : Int) * 52431645826664672566450419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH5)) = q11EdgeS001G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 4 1 q11EdgeS001G036082P06LogH5 q11EdgeS001G036082P06LogH4 q11EdgeS001G036082P06LogH5_exact hBridge32
theorem q11EdgeS001G036082P06LogH3_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 3 3 = q11EdgeS001G036082P06LogH3 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH3 = N3.frac (249926301118275763761490607970444799326318757292551) (1749412944422692802568773453936941620238953845175357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH4 = N3.frac (5825987707275069883100116) (52431645826664672566450419) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52431645826664672566450419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249916134917527543224110493419563088605564835025051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (5825987707275069883100116 : Int) * (249916134917527543224110493419563088605564835025051 : Int) = (1452314392602933911444935840244388679131752500 : Int) * 4766513256969515687859129 * 52431645826664672566450419 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH4) = N3.frac (1452314392602933911444935840244388679131752500) (249916134917527543224110493419563088605564835025051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249916134917527543224110493419563088605564835025051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1749412944422692802568773453936941620238953845175357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249916134917527543224110493419563088605564835025051 + (1452314392602933911444935840244388679131752500 : Int) * 7) * (1749412944422692802568773453936941620238953845175357 : Int) = (249926301118275763761490607970444799326318757292551 : Int) * 7 * 249916134917527543224110493419563088605564835025051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH4)) = N3.frac (249926301118275763761490607970444799326318757292551) (1749412944422692802568773453936941620238953845175357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1749412944422692802568773453936941620238953845175357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1749412944422692802568773453936941620238953845175357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249926301118275763761490607970444799326318757292551 : Int) * 1749412944422692802568773453936941620238953845175357 = (249926301118275763761490607970444799326318757292551 : Int) * 1749412944422692802568773453936941620238953845175357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH4)) = q11EdgeS001G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 3 2 q11EdgeS001G036082P06LogH4 q11EdgeS001G036082P06LogH3 q11EdgeS001G036082P06LogH4_exact hBridge32
theorem q11EdgeS001G036082P06LogH2_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 2 4 = q11EdgeS001G036082P06LogH2 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH2 = N3.frac (8338911502258416262018533040306612793705355049583165610568833670500744280928) (41692999957524199024107403721263405128431179844663819718265710276884591420265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH3 = N3.frac (249926301118275763761490607970444799326318757292551) (1749412944422692802568773453936941620238953845175357) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749412944422692802568773453936941620238953845175357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8338599991504839804821480744252681025686235968932763943653142055376918284053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (249926301118275763761490607970444799326318757292551 : Int) * (8338599991504839804821480744252681025686235968932763943653142055376918284053 : Int) = (62302150715291439410459210786353603823816130080333383138323024765199375 : Int) * 4766513256969515687859129 * 1749412944422692802568773453936941620238953845175357 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH3) = N3.frac (62302150715291439410459210786353603823816130080333383138323024765199375) (8338599991504839804821480744252681025686235968932763943653142055376918284053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8338599991504839804821480744252681025686235968932763943653142055376918284053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41692999957524199024107403721263405128431179844663819718265710276884591420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8338599991504839804821480744252681025686235968932763943653142055376918284053 + (62302150715291439410459210786353603823816130080333383138323024765199375 : Int) * 5) * (41692999957524199024107403721263405128431179844663819718265710276884591420265 : Int) = (8338911502258416262018533040306612793705355049583165610568833670500744280928 : Int) * 5 * 8338599991504839804821480744252681025686235968932763943653142055376918284053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH3)) = N3.frac (8338911502258416262018533040306612793705355049583165610568833670500744280928) (41692999957524199024107403721263405128431179844663819718265710276884591420265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41692999957524199024107403721263405128431179844663819718265710276884591420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41692999957524199024107403721263405128431179844663819718265710276884591420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8338911502258416262018533040306612793705355049583165610568833670500744280928 : Int) * 41692999957524199024107403721263405128431179844663819718265710276884591420265 = (8338911502258416262018533040306612793705355049583165610568833670500744280928 : Int) * 41692999957524199024107403721263405128431179844663819718265710276884591420265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH3)) = q11EdgeS001G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 2 3 q11EdgeS001G036082P06LogH3 q11EdgeS001G036082P06LogH2 q11EdgeS001G036082P06LogH3_exact hBridge32
theorem q11EdgeS001G036082P06LogH1_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 1 5 = q11EdgeS001G036082P06LogH1 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH1 = N3.frac (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279) (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH2 = N3.frac (8338911502258416262018533040306612793705355049583165610568833670500744280928) (41692999957524199024107403721263405128431179844663819718265710276884591420265) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41692999957524199024107403721263405128431179844663819718265710276884591420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (8338911502258416262018533040306612793705355049583165610568833670500744280928 : Int) * (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) = (415748257698829773603046887188434551600964837710964837802656472098191264563452353360357625804000 : Int) * 4766513256969515687859129 * 41692999957524199024107403721263405128431179844663819718265710276884591420265 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH2) = N3.frac (415748257698829773603046887188434551600964837710964837802656472098191264563452353360357625804000) (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 + (415748257698829773603046887188434551600964837710964837802656472098191264563452353360357625804000 : Int) * 3) * (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) = (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279 : Int) * 3 * 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH2)) = N3.frac (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279) (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279 : Int) * 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 = (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279 : Int) * 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH2)) = q11EdgeS001G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 1 4 q11EdgeS001G036082P06LogH2 q11EdgeS001G036082P06LogH1 q11EdgeS001G036082P06LogH2_exact hBridge32
theorem q11EdgeS001G036082P06LogH0_exact : hsum (q11EdgeS001G036082P06LogY ^ 2) 0 6 = q11EdgeS001G036082P06LogH0 := by
  have hBridge1 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt2 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge6 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge8 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P06LogH0 = N3.frac (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348) (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P06LogH1 = N3.frac (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279) (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837) := rfl
  have hInt19 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (249282090106264605625 : Int) * (13249098216282268771234930606996240186308602137904757904478565385271467838278404506209500980249527279 : Int) * (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) = (3302762895378026186075301627372524620961695055171226402101918101972642892025471390572848316020226366915400040395614344375 : Int) * 4766513256969515687859129 * 39746047404073709824383982680327155255271003519201140818922288186398108941041523161568421867871169837 := rfl
  have hBridge23 : ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH1) = N3.frac (3302762895378026186075301627372524620961695055171226402101918101972642892025471390572848316020226366915400040395614344375) (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 + (3302762895378026186075301627372524620961695055171226402101918101972642892025471390572848316020226366915400040395614344375 : Int) * 1) * (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) = (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348 : Int) * 1 * 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH1)) = N3.frac (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348) (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348 : Int) * 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 = (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348 : Int) * 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P06LogY ^ 2) * q11EdgeS001G036082P06LogH1)) = q11EdgeS001G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 0 5 q11EdgeS001G036082P06LogH1 q11EdgeS001G036082P06LogH0 q11EdgeS001G036082P06LogH1_exact hBridge32
theorem q11EdgeS001G036082P06LogP0_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P06LogP0 := by
  have hBridge1 : q11EdgeS001G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P06LogP1_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P06LogP1 := by
  have hBridge1 : q11EdgeS001G036082P06LogP1 = N3.frac (249282090106264605625) (4766513256969515687859129) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (249282090106264605625 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 1 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP0 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (249282090106264605625 : Int) * 4766513256969515687859129 = (249282090106264605625 : Int) * 4766513256969515687859129 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP0 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 0 q11EdgeS001G036082P06LogP0 q11EdgeS001G036082P06LogP1 q11EdgeS001G036082P06LogP0_exact hBridge19
theorem q11EdgeS001G036082P06LogP2_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P06LogP2 := by
  have hBridge1 : q11EdgeS001G036082P06LogP2 = N3.frac (62141560447747825977743678908636781640625) (22719648628866140293100953947233008055051348638641) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP1 = N3.frac (249282090106264605625) (4766513256969515687859129) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22719648628866140293100953947233008055051348638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249282090106264605625 : Int) * (249282090106264605625 : Int) * (22719648628866140293100953947233008055051348638641 : Int) = (62141560447747825977743678908636781640625 : Int) * 4766513256969515687859129 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP1 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (62141560447747825977743678908636781640625) (22719648628866140293100953947233008055051348638641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22719648628866140293100953947233008055051348638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22719648628866140293100953947233008055051348638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62141560447747825977743678908636781640625 : Int) * 22719648628866140293100953947233008055051348638641 = (62141560447747825977743678908636781640625 : Int) * 22719648628866140293100953947233008055051348638641 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP1 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 1 q11EdgeS001G036082P06LogP1 q11EdgeS001G036082P06LogP2 q11EdgeS001G036082P06LogP1_exact hBridge19
theorem q11EdgeS001G036082P06LogP3_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P06LogP3 := by
  have hBridge1 : q11EdgeS001G036082P06LogP3 = N3.frac (15490778070879362266590258909609958044811546913660256103515625) (108293506383179737724954295379904948385535532064061869398092753965934003689) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP2 = N3.frac (62141560447747825977743678908636781640625) (22719648628866140293100953947233008055051348638641) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (22719648628866140293100953947233008055051348638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108293506383179737724954295379904948385535532064061869398092753965934003689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62141560447747825977743678908636781640625 : Int) * (249282090106264605625 : Int) * (108293506383179737724954295379904948385535532064061869398092753965934003689 : Int) = (15490778070879362266590258909609958044811546913660256103515625 : Int) * 22719648628866140293100953947233008055051348638641 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP2 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (15490778070879362266590258909609958044811546913660256103515625) (108293506383179737724954295379904948385535532064061869398092753965934003689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108293506383179737724954295379904948385535532064061869398092753965934003689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108293506383179737724954295379904948385535532064061869398092753965934003689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15490778070879362266590258909609958044811546913660256103515625 : Int) * 108293506383179737724954295379904948385535532064061869398092753965934003689 = (15490778070879362266590258909609958044811546913660256103515625 : Int) * 108293506383179737724954295379904948385535532064061869398092753965934003689 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP2 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 2 q11EdgeS001G036082P06LogP2 q11EdgeS001G036082P06LogP3 q11EdgeS001G036082P06LogP2_exact hBridge19
theorem q11EdgeS001G036082P06LogP4_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P06LogP4 := by
  have hBridge1 : q11EdgeS001G036082P06LogP4 = N3.frac (3861573534881096986209150642839411402719280784974973301645924387732837066650390625) (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP3 = N3.frac (15490778070879362266590258909609958044811546913660256103515625) (108293506383179737724954295379904948385535532064061869398092753965934003689) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (108293506383179737724954295379904948385535532064061869398092753965934003689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15490778070879362266590258909609958044811546913660256103515625 : Int) * (249282090106264605625 : Int) * (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 : Int) = (3861573534881096986209150642839411402719280784974973301645924387732837066650390625 : Int) * 108293506383179737724954295379904948385535532064061869398092753965934003689 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP3 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (3861573534881096986209150642839411402719280784974973301645924387732837066650390625) (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3861573534881096986209150642839411402719280784974973301645924387732837066650390625 : Int) * 516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 = (3861573534881096986209150642839411402719280784974973301645924387732837066650390625 : Int) * 516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP3 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 3 q11EdgeS001G036082P06LogP3 q11EdgeS001G036082P06LogP4 q11EdgeS001G036082P06LogP3_exact hBridge19
theorem q11EdgeS001G036082P06LogP5_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P06LogP5 := by
  have hBridge1 : q11EdgeS001G036082P06LogP5 = N3.frac (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625) (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP4 = N3.frac (3861573534881096986209150642839411402719280784974973301645924387732837066650390625) (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3861573534881096986209150642839411402719280784974973301645924387732837066650390625 : Int) * (249282090106264605625 : Int) * (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 : Int) = (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625 : Int) * 516182433819139088628363411432820198120402643106508322323666080342832583649889911189200283998326881 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP4 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625) (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625 : Int) * 2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 = (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625 : Int) * 2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP4 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 4 q11EdgeS001G036082P06LogP4 q11EdgeS001G036082P06LogP5 q11EdgeS001G036082P06LogP4_exact hBridge19
theorem q11EdgeS001G036082P06LogP6_exact : (q11EdgeS001G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P06LogP6 := by
  have hBridge1 : q11EdgeS001G036082P06LogP6 = N3.frac (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625) (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721) := rfl
  have hBridge2 : q11EdgeS001G036082P06LogP5 = N3.frac (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625) (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649) := rfl
  have hBridge3 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hInt4 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge8 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge10 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge9.trans hBridge8
  have hInt11 : (2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (962621121874196346990995201878743465667239280292494367527502434750320304055078193066391849517822265625 : Int) * (249282090106264605625 : Int) * (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 : Int) = (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625 : Int) * 2460390413813716139839815023624604214400597040453654599469080727129970479247716568426151277196502529938933979674480821946649 * 4766513256969515687859129 := rfl
  have hBridge15 : (q11EdgeS001G036082P06LogP5 * (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625) (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625 : Int) * 11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 = (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625 : Int) * 11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 := rfl
  have hBridge19 : (q11EdgeS001G036082P06LogP5 * (q11EdgeS001G036082P06LogY ^ 2)) = q11EdgeS001G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06LogY ^ 2) 5 q11EdgeS001G036082P06LogP5 q11EdgeS001G036082P06LogP6 q11EdgeS001G036082P06LogP5_exact hBridge19
def q11EdgeS001G036082P06LogPositive : QI := ⟨((373110128851 : Rat) / 549755813888), ((93277532213 : Rat) / 137438953472)⟩
theorem q11EdgeS001G036082P06LogPositive_exact : logPos q11EdgeS001G036082P06LogArgument q11EdgeS001G036082P06LogK = q11EdgeS001G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P06LogArgument q11EdgeS001G036082P06LogK q11EdgeS001G036082P06LogDown q11EdgeS001G036082P06LogUp q11EdgeS001G036082P06LogY q11EdgeS001G036082P06LogH0 q11EdgeS001G036082P06LogP6 q11EdgeS001G036082P06LogPositive
    q11EdgeS001G036082P06LogDown_exact q11EdgeS001G036082P06LogUp_exact q11EdgeS001G036082P06LogY_exact q11EdgeS001G036082P06LogH0_exact q11EdgeS001G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06LogDown = N3.frac (1083722958101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P06LogUp = N3.frac (541861479051) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P06LogY = N3.frac (-15788669675) (2183234585877) := rfl
  have hBridge7 : q11EdgeS001G036082P06LogH0 = N3.frac (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348) (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973) := rfl
  have hBridge8 : q11EdgeS001G036082P06LogP6 = N3.frac (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625) (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083722958101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083722958100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183234585877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183234585876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15788669675 : Int) * 1 < (0 : Int) * 2183234585877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15788669674 rfl
  have hBridge16 : q11EdgeS001G036082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P06LogY) = N3.frac (15788669675) (2183234585877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15788669675) (2183234585877))
  have hInt18 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15788669675 : Int) * (189453364626551520793851832120721897033466933809986575385521317907109699544966201240204221192446715031664831834975418904236348 : Int) * (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) = (-2991216592905951696183020348247632754800771837960967254946481866106017380103969160421159777948175788673813195156851000823738156700346900 : Int) * 2183234585877 * 189450061863656142767665756819094524508845972114931404159119215989007726902074175768813648344130694805297916434935023289891973 := rfl
  have hBridge22 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0) = N3.frac (-2991216592905951696183020348247632754800771837960967254946481866106017380103969160421159777948175788673813195156851000823738156700346900) (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2991216592905951696183020348247632754800771837960967254946481866106017380103969160421159777948175788673813195156851000823738156700346900 : Int) * (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) = (-5982433185811903392366040696495265509601543675921934509892963732212034760207938320842319555896351577347626390313702001647476313400693800 : Int) * 1 * 413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) = N3.frac (-5982433185811903392366040696495265509601543675921934509892963732212034760207938320842319555896351577347626390313702001647476313400693800) (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25603847636567014644002273886324023965622338331393095698188755316350060879503134391856108570327445843044146105826255056430607238137468204713857049225519354633317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15788669675 : Int) * (239964205241236936330537030781118858249284585771083716853274688027492326134255449533856641471505965954260885715484619140625 : Int) * (25603847636567014644002273886324023965622338331393095698188755316350060879503134391856108570327445843044146105826255056430607238137468204713857049225519354633317 : Int) = (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 2183234585877 * 11727483524763790599618240075863779621780681714095985629014106113432006583032058654630094699703033877783951189564785070122132904760831116661065608721 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) = N3.frac (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875) (25603847636567014644002273886324023965622338331393095698188755316350060879503134391856108570327445843044146105826255056430607238137468204713857049225519354633317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183234585877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15788669675 : Int) * (-15788669675 : Int) * (4766513256969515687859129 : Int) = (249282090106264605625 : Int) * 2183234585877 * 2183234585877 := rfl
  have hBridge37 : (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) = N3.frac (249282090106264605625) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P06LogY ^ 2) = (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogY) := pow_two q11EdgeS001G036082P06LogY
  have hBridge39 : (q11EdgeS001G036082P06LogY ^ 2) = N3.frac (249282090106264605625) (4766513256969515687859129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4766513256969515687859129 - (249282090106264605625 : Int) * 1) * (4766513256969515687859129 : Int) = (4766263974879409423253504 : Int) * 1 * 4766513256969515687859129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2)) = N3.frac (4766263974879409423253504) (4766513256969515687859129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25603847636567014644002273886324023965622338331393095698188755316350060879503134391856108570327445843044146105826255056430607238137468204713857049225519354633317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4766513256969515687859129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25602508590537031769981233716377682919062884879601333985903757028704412640126061571310104706022382793320437721547000351961051660111105670966487612256067300360192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4766263974879409423253504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 4766513256969515687859129 * (25602508590537031769981233716377682919062884879601333985903757028704412640126061571310104706022382793320437721547000351961051660111105670966487612256067300360192 : Int) = (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 25603847636567014644002273886324023965622338331393095698188755316350060879503134391856108570327445843044146105826255056430607238137468204713857049225519354633317 * (4766263974879409423253504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))) = N3.frac (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875) (25602508590537031769981233716377682919062884879601333985903757028704412640126061571310104706022382793320437721547000351961051660111105670966487612256067300360192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25602508590537031769981233716377682919062884879601333985903757028704412640126061571310104706022382793320437721547000351961051660111105670966487612256067300360192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * (12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 : Int) = (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 1 * 25602508590537031769981233716377682919062884879601333985903757028704412640126061571310104706022382793320437721547000351961051660111105670966487612256067300360192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2)))) = N3.frac (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875) (12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G036082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G036082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G036082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541861479051 : Int) * 1099511627776 - (1083722958101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083722958101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083722958101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083722958101 : Int) = (1 : Int) * 1099511627776 * (1083722958101 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) / q11EdgeS001G036082P06LogDown) = N3.frac (1) (1083722958101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5982433185811903392366040696495265509601543675921934509892963732212034760207938320842319555896351577347626390313702001647476313400693800 : Int) * 12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 - (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321) * (140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056 : Int) = (-2036703983975595085499293961952419507816899656171062163841465733732168550776965911525278482385700651804512106895806587670316487057898201820744835543187398592425 : Int) * 413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 * 12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) = N3.frac (-2036703983975595085499293961952419507816899656171062163841465733732168550776965911525278482385700651804512106895806587670316487057898201820744835543187398592425) (140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2036703983975595085499293961952419507816899656171062163841465733732168550776965911525278482385700651804512106895806587670316487057898201820744835543187398592425 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056) * (67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000 : Int) = (45570365220252647684965030635078499545831755605280693262109070797127471191437396186996473890141321786299582238600569376784546693369216328641225604547634805585256372675313814851 : Int) * 140813797247953674734896785440077256054845866837807336922470663657874269520693338642205575883123105363262407468508501935785784130611081190315681867408370151981056 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogK : Rat) * L2.lo)) = N3.frac (45570365220252647684965030635078499545831755605280693262109070797127471191437396186996473890141321786299582238600569376784546693369216328641225604547634805585256372675313814851) (67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5982433185811903392366040696495265509601543675921934509892963732212034760207938320842319555896351577347626390313702001647476313400693800 : Int) * 12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 + (3788715570377793676131855794358392879811103129808845972167584491304753655931128994758695240998513621243621283334712684154510498046875 : Int) * 413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321) * (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) = (-678901327991865028499764626200225653168479593756744895985607459295966564994118174612806557893706740439891407401503761901005606566076656152355261381318813853725 : Int) * 413613927357271349692491937214889623022188562753521754007596756932834201627203025266961973634183684256808871733436317787710651792721465321 * 12801254295268515884990616858188841459531442439800666992951878514352206320063030785655052353011191396660218860773500175980525830055552835483243806128033650180096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) = N3.frac (-678901327991865028499764626200225653168479593756744895985607459295966564994118174612806557893706740439891407401503761901005606566076656152355261381318813853725) (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083722958101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-678901327991865028499764626200225653168479593756744895985607459295966564994118174612806557893706740439891407401503761901005606566076656152355261381318813853725 : Int) * 1083722958101 + (1 : Int) * 46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352) * (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) = (-678901327948553283496010565284976098222489224107859414919023208969726625786019208314496902061963024574670941017295690722820029372095574060821060344740847724573 : Int) * 46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 * 1083722958101 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) / q11EdgeS001G036082P06LogDown)) = N3.frac (-678901327948553283496010565284976098222489224107859414919023208969726625786019208314496902061963024574670941017295690722820029372095574060821060344740847724573) (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-678901327948553283496010565284976098222489224107859414919023208969726625786019208314496902061963024574670941017295690722820029372095574060821060344740847724573 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352) * (22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000 : Int) = (15190121740104868544415133792521411636261063687072305299625047685940784847642055708343456786056861588717213686398300153498265659571132460215357303248700676665584763580352161343 : Int) * 46937932415984558244965595146692418684948622279269112307490221219291423173564446214068525294374368454420802489502833978595261376870360396771893955802790050660352 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) / q11EdgeS001G036082P06LogDown)) + ((q11EdgeS001G036082P06LogK : Rat) * L2.hi)) = N3.frac (15190121740104868544415133792521411636261063687072305299625047685940784847642055708343456786056861588717213686398300153498265659571132460215357303248700676665584763580352161343) (22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746220257702 : Int) * 67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000 ≤ (45570365220252647684965030635078499545831755605280693262109070797127471191437396186996473890141321786299582238600569376784546693369216328641225604547634805585256372675313814851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33023244516002301294596304960584904295862306874175394157596854717251320987740597656711798593151355226710444113570605231284108193589941033799192342806959210511580498443292901376 rfl
  have hInt115 : (45570365220252647684965030635078499545831755605280693262109070797127471191437396186996473890141321786299582238600569376784546693369216328641225604547634805585256372675313814851 : Int) * 1099511627776 < ((746220257702 : Int)+1) * 67145250915505254142235176773108127620146687907127064191088992909371504555079144784071720067559769326811984762434245078938381257348576159627762731270012928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34122006399502952847638871812523223324284381032951670033492138192120183567338547127359921474408414100101540648863639847654273063758635125828570388463053717488419501556707098623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogK : Rat) * L2.lo))) = N3.frac (746220257702) 1099511627776 := root129_rdn_cert (746220257702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746220257704 : Int)-1) * 22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000 < (15190121740104868544415133792521411636261063687072305299625047685940784847642055708343456786056861588717213686398300153498265659571132460215357303248700676665584763580352161343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11333826055969567417205912522191912822650830786150408617726426825913567831971129166450720101435023798823393653089256309164903945248678047879139421469235275137126689561712263167 rfl
  have hInt119 : (15190121740104868544415133792521411636261063687072305299625047685940784847642055708343456786056861588717213686398300153498265659571132460215357303248700676665584763580352161343 : Int) * 1099511627776 ≤ (746220257704 : Int) * 22381750305168418047411725591036042540048895969042354730362997636457168185026381594690573355853256442270661587478081692979460419116192053209254243756670976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11047924249198850630205813068844129717398065182891946112636570810543600353055252428239853254418232643447267934388825383814556473867514005330114822287435700862873310438287736832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) / q11EdgeS001G036082P06LogDown)) + ((q11EdgeS001G036082P06LogK : Rat) * L2.hi))) = N3.frac (746220257704) 1099511627776 := root129_rup_cert (746220257704 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P06LogPositive.lo = N3.frac (373110128851) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G036082P06LogPositive.hi = N3.frac (93277532213) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746220257702 : Int) * 549755813888 = (373110128851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogK : Rat) * L2.lo))) = q11EdgeS001G036082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746220257704 : Int) * 137438953472 = (93277532213 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P06LogY * q11EdgeS001G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P06LogY) * q11EdgeS001G036082P06LogP6) / ((1 : Rat) - (q11EdgeS001G036082P06LogY ^ 2))))) + ((q11EdgeS001G036082P06LogUp - q11EdgeS001G036082P06LogDown) / q11EdgeS001G036082P06LogDown)) + ((q11EdgeS001G036082P06LogK : Rat) * L2.hi))) = q11EdgeS001G036082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P06LogValue : QI := ⟨((373110128851 : Rat) / 549755813888), ((93277532213 : Rat) / 137438953472)⟩
theorem q11EdgeS001G036082P06LogValue_exact : logI q11EdgeS001G036082P06LogArgument = q11EdgeS001G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P06LogArgument q11EdgeS001G036082P06LogK q11EdgeS001G036082P06LogPositive q11EdgeS001G036082P06LogValue q11EdgeS001G036082P06LogK_exact q11EdgeS001G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06LogArgument = N3.frac (757182475478977087387991678892008919361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (757182475478977087387991678892008919361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757182475478977087387991678892008919360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P06LogPositive.lo = N3.frac (373110128851) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G036082P06LogPositive.hi = N3.frac (93277532213) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G036082P06LogValue.lo = N3.frac (373110128851) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G036082P06LogValue.hi = N3.frac (93277532213) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373110128851 : Int) * 549755813888 = (373110128851 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G036082P06LogPositive.lo = q11EdgeS001G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93277532213 : Int) * 137438953472 = (93277532213 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G036082P06LogPositive.hi = q11EdgeS001G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P06AtanMagnitude : Rat := ((27391231796520824481 : Rat) / 2627336321875000000)
def q11EdgeS001G036082P06AtanReduced : Rat := ((2627336321875000000 : Rat) / 27391231796520824481)
def q11EdgeS001G036082P06AtanRatio : Rat := ((2627336321875000000 : Rat) / 27391231796520824481)
def q11EdgeS001G036082P06AtanDown : Rat := ((105463925735 : Rat) / 1099511627776)
def q11EdgeS001G036082P06AtanUp : Rat := ((13182990717 : Rat) / 137438953472)
def q11EdgeS001G036082P06AtanIndex : Nat := 0
theorem q11EdgeS001G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P06AtanArgument = q11EdgeS001G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P06AtanArgument = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (27391231796520824481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27391231796520824481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P06AtanMagnitude = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27391231796520824481 : Int) * 2627336321875000000 = (27391231796520824481 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082P06AtanArgument = q11EdgeS001G036082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P06AtanMagnitude = q11EdgeS001G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P06AtanMagnitude = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (27391231796520824481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24763895474645824480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (27391231796520824481 : Int) = (2627336321875000000 : Int) * 1 * (27391231796520824481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P06AtanMagnitude) = N3.frac (2627336321875000000) (27391231796520824481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P06AtanReduced = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hInt14 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 27391231796520824481 = (2627336321875000000 : Int) * 27391231796520824481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P06AtanMagnitude) = q11EdgeS001G036082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P06AtanIndex_exact : atIdx q11EdgeS001G036082P06AtanReduced = q11EdgeS001G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P06AtanReduced = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (27391231796520824481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27391231796520824480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 27391231796520824481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6372541221520824480 rfl
  have hBridge13 : q11EdgeS001G036082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P06AtanIndex]
theorem q11EdgeS001G036082P06AtanRatio_exact : (q11EdgeS001G036082P06AtanReduced - (q11EdgeS001G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P06AtanReduced * ((q11EdgeS001G036082P06AtanIndex : Rat) / 4)) = q11EdgeS001G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P06AtanReduced = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 27391231796520824481) * (27391231796520824481 : Int) = (2627336321875000000 : Int) * 27391231796520824481 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P06AtanReduced - ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (27391231796520824481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 27391231796520824481 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P06AtanReduced * ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P06AtanReduced * ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (27391231796520824481 : Int) = (2627336321875000000 : Int) * 27391231796520824481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P06AtanReduced - ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P06AtanReduced * ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (27391231796520824481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P06AtanRatio = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hInt35 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (27391231796520824481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 27391231796520824481 = (2627336321875000000 : Int) * 27391231796520824481 := rfl
  have hBridge38 : ((q11EdgeS001G036082P06AtanReduced - ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P06AtanReduced * ((q11EdgeS001G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P06AtanDown_exact : rdn q11EdgeS001G036082P06AtanRatio = q11EdgeS001G036082P06AtanDown := by
  have hBridge1 : q11EdgeS001G036082P06AtanRatio = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hInt2 : 0 < (27391231796520824481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105463925735 : Int) * 27391231796520824481 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1347061954846081465 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((105463925735 : Int)+1) * 27391231796520824481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26044169841674743015 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P06AtanRatio) = N3.frac (105463925735) 1099511627776 := root129_rdn_cert (105463925735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105463925735 : Int) * 1099511627776 = (105463925735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P06AtanRatio) = q11EdgeS001G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P06AtanUp_exact : rup q11EdgeS001G036082P06AtanRatio = q11EdgeS001G036082P06AtanUp := by
  have hBridge1 : q11EdgeS001G036082P06AtanRatio = N3.frac (2627336321875000000) (27391231796520824481) := rfl
  have hInt2 : 0 < (27391231796520824481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105463925736 : Int)-1) * 27391231796520824481 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347061954846081464 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (105463925736 : Int) * 27391231796520824481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26044169841674743016 rfl
  have hBridge5 : (rup q11EdgeS001G036082P06AtanRatio) = N3.frac (105463925736) 1099511627776 := root129_rup_cert (105463925736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P06AtanUp = N3.frac (13182990717) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105463925736 : Int) * 137438953472 = (13182990717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P06AtanRatio) = q11EdgeS001G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P06AtanH0 : Rat := ((254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS001G036082P06AtanH1 : Rat := ((70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553 : Rat) / (99 * 2 ^ 320))
def q11EdgeS001G036082P06AtanH2 : Rat := ((173776509114386632566640075504657668688159469422125335190073367820386293699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G036082P06AtanH3 : Rat := ((143661079661919784363121857177853971990043961864799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G036082P06AtanH4 : Rat := ((13198080259077982564155911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P06AtanP1 : Rat := ((11122639631437595290225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P06AtanP2 : Rat := ((123713112370826245595982553451977101980550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P06AtanP3 : Rat := ((1376016366584244642793364512174157483365255468368052848052180140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P06AtanP4 : Rat := ((15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P06AtanP5 : Rat := ((170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P06AtanP6 : Rat := ((1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P06AtanH6_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 6 0 = q11EdgeS001G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P06AtanH5_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 5 1 = q11EdgeS001G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11122639631437595290225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH6)) = q11EdgeS001G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 5 0 q11EdgeS001G036082P06AtanH6 q11EdgeS001G036082P06AtanH5 q11EdgeS001G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52013cfad450a1af : q11EdgeS001G036082P06AtanH4 = N3.frac (13198080259077982564155911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanH4_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 4 2 = q11EdgeS001G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH4 = N3.frac (13198080259077982564155911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52013cfad450a1af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11122639631437595290225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11122639631437595290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH5) = N3.frac (-11122639631437595290225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11122639631437595290225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198080259077982564155911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH5)) = N3.frac (13198080259077982564155911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198080259077982564155911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198080259077982564155911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH5)) = q11EdgeS001G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 4 1 q11EdgeS001G036082P06AtanH5 q11EdgeS001G036082P06AtanH4 q11EdgeS001G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51440edc2eb4c250 : q11EdgeS001G036082P06AtanH3 = N3.frac (143661079661919784363121857177853971990043961864799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanH3_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 3 3 = q11EdgeS001G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH3 = N3.frac (143661079661919784363121857177853971990043961864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51440edc2eb4c250
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH4 = N3.frac (13198080259077982564155911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52013cfad450a1af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11122639631437595290225 : Int) * (13198080259077982564155911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-146797490548514934148991608722578136556194269975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH4) = N3.frac (-146797490548514934148991608722578136556194269975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-146797490548514934148991608722578136556194269975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143661079661919784363121857177853971990043961864799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH4)) = N3.frac (143661079661919784363121857177853971990043961864799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143661079661919784363121857177853971990043961864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143661079661919784363121857177853971990043961864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH4)) = q11EdgeS001G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 3 2 q11EdgeS001G036082P06AtanH4 q11EdgeS001G036082P06AtanH3 q11EdgeS001G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bc9b1d5cbd8d11e : q11EdgeS001G036082P06AtanH2 = N3.frac (173776509114386632566640075504657668688159469422125335190073367820386293699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanH2_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 2 4 = q11EdgeS001G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH2 = N3.frac (173776509114386632566640075504657668688159469422125335190073367820386293699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bc9b1d5cbd8d11e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH3 = N3.frac (143661079661919784363121857177853971990043961864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51440edc2eb4c250
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11122639631437595290225 : Int) * (143661079661919784363121857177853971990043961864799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-228270059734683212421275413778252875752287273712188332793129221516612825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH3) = N3.frac (-228270059734683212421275413778252875752287273712188332793129221516612825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-228270059734683212421275413778252875752287273712188332793129221516612825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173776509114386632566640075504657668688159469422125335190073367820386293699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH3)) = N3.frac (173776509114386632566640075504657668688159469422125335190073367820386293699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173776509114386632566640075504657668688159469422125335190073367820386293699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173776509114386632566640075504657668688159469422125335190073367820386293699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH3)) = q11EdgeS001G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 2 3 q11EdgeS001G036082P06AtanH3 q11EdgeS001G036082P06AtanH2 q11EdgeS001G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec3ae4ee750392e1 : q11EdgeS001G036082P06AtanH1 = N3.frac (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanH1_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 1 5 = q11EdgeS001G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH1 = N3.frac (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec3ae4ee750392e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH2 = N3.frac (173776509114386632566640075504657668688159469422125335190073367820386293699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3bc9b1d5cbd8d11e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11122639631437595290225 : Int) * (173776509114386632566640075504657668688159469422125335190073367820386293699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-386570697457710650716508705704359402266513376182266191895425181561098848191221620186365198758455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH2) = N3.frac (-386570697457710650716508705704359402266513376182266191895425181561098848191221620186365198758455) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-386570697457710650716508705704359402266513376182266191895425181561098848191221620186365198758455 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH2)) = N3.frac (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH2)) = q11EdgeS001G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 1 4 q11EdgeS001G036082P06AtanH2 q11EdgeS001G036082P06AtanH1 q11EdgeS001G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_224379d0b77e7bf9 : q11EdgeS001G036082P06AtanH0 = N3.frac (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanH0_exact : hsum (-q11EdgeS001G036082P06AtanDown ^ 2) 0 6 = q11EdgeS001G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge8 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (-11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P06AtanH0 = N3.frac (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_224379d0b77e7bf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P06AtanH1 = N3.frac (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec3ae4ee750392e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11122639631437595290225 : Int) * (70101001487932322068319207597890860379622735861587275216356947876572152102569916530571383670148553 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-779708177353141881774118009297461511597820622868431522662115687021631383680247918928772221676649936977322424718898794425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH1) = N3.frac (-779708177353141881774118009297461511597820622868431522662115687021631383680247918928772221676649936977322424718898794425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-779708177353141881774118009297461511597820622868431522662115687021631383680247918928772221676649936977322424718898794425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH1)) = N3.frac (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P06AtanDown ^ 2)) * q11EdgeS001G036082P06AtanH1)) = q11EdgeS001G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P06AtanDown ^ 2) 0 5 q11EdgeS001G036082P06AtanH1 q11EdgeS001G036082P06AtanH0 q11EdgeS001G036082P06AtanH1_exact hBridge33
theorem q11EdgeS001G036082P06AtanP0_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e6d9a9a28058926 : q11EdgeS001G036082P06AtanP1 = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP1_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP1 = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e6d9a9a28058926
  have hBridge2 : q11EdgeS001G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP0 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11122639631437595290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11122639631437595290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP0 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 0 q11EdgeS001G036082P06AtanP0 q11EdgeS001G036082P06AtanP1 q11EdgeS001G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91f9c4089ba0b649 : q11EdgeS001G036082P06AtanP2 = N3.frac (123713112370826245595982553451977101980550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP2_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP2 = N3.frac (123713112370826245595982553451977101980550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91f9c4089ba0b649
  have hBridge2 : q11EdgeS001G036082P06AtanP1 = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e6d9a9a28058926
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11122639631437595290225 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123713112370826245595982553451977101980550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP1 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (123713112370826245595982553451977101980550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123713112370826245595982553451977101980550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123713112370826245595982553451977101980550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP1 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 1 q11EdgeS001G036082P06AtanP1 q11EdgeS001G036082P06AtanP2 q11EdgeS001G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df96dda82e98e040 : q11EdgeS001G036082P06AtanP3 = N3.frac (1376016366584244642793364512174157483365255468368052848052180140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP3_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP3 = N3.frac (1376016366584244642793364512174157483365255468368052848052180140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df96dda82e98e040
  have hBridge2 : q11EdgeS001G036082P06AtanP2 = N3.frac (123713112370826245595982553451977101980550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91f9c4089ba0b649
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123713112370826245595982553451977101980550625 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1376016366584244642793364512174157483365255468368052848052180140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP2 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (1376016366584244642793364512174157483365255468368052848052180140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1376016366584244642793364512174157483365255468368052848052180140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1376016366584244642793364512174157483365255468368052848052180140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP2 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 2 q11EdgeS001G036082P06AtanP2 q11EdgeS001G036082P06AtanP3 q11EdgeS001G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efb9c0ed5e1d6cda : q11EdgeS001G036082P06AtanP4 = N3.frac (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP4_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP4 = N3.frac (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efb9c0ed5e1d6cda
  have hBridge2 : q11EdgeS001G036082P06AtanP3 = N3.frac (1376016366584244642793364512174157483365255468368052848052180140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df96dda82e98e040
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1376016366584244642793364512174157483365255468368052848052180140625 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP3 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP3 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 3 q11EdgeS001G036082P06AtanP3 q11EdgeS001G036082P06AtanP4 q11EdgeS001G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d2fe357f7376e16 : q11EdgeS001G036082P06AtanP5 = N3.frac (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP5_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP5 = N3.frac (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d2fe357f7376e16
  have hBridge2 : q11EdgeS001G036082P06AtanP4 = N3.frac (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efb9c0ed5e1d6cda
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15304934172476681845422697193312829796922679710588046078409386381228309703955778187890625 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP4 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP4 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 4 q11EdgeS001G036082P06AtanP4 q11EdgeS001G036082P06AtanP5 q11EdgeS001G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9ed72f1c22fff01 : q11EdgeS001G036082P06AtanP6 = N3.frac (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanP6_exact : (q11EdgeS001G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P06AtanP6 = N3.frac (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9ed72f1c22fff01
  have hBridge2 : q11EdgeS001G036082P06AtanP5 = N3.frac (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d2fe357f7376e16
  have hBridge3 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105463925735 : Int) * (105463925735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11122639631437595290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P06AtanDown ^ 2) = (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanDown) := pow_two q11EdgeS001G036082P06AtanDown
  have hBridge10 : (q11EdgeS001G036082P06AtanDown ^ 2) = N3.frac (11122639631437595290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170231267383332698028356161548446482646119899875906619466409869435338900512218180620966342505055097627431640625 : Int) * (11122639631437595290225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P06AtanP5 * (q11EdgeS001G036082P06AtanDown ^ 2)) = N3.frac (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P06AtanP5 * (q11EdgeS001G036082P06AtanDown ^ 2)) = q11EdgeS001G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P06AtanDown ^ 2) 5 q11EdgeS001G036082P06AtanP5 q11EdgeS001G036082P06AtanP6 q11EdgeS001G036082P06AtanP5_exact hBridge19
def q11EdgeS001G036082P06AtanSeries : QI := ⟨((422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Rat) / (1287 * 2 ^ 520)), ((422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G036082P06AtanShifted : QI := ⟨((422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Rat) / (1287 * 2 ^ 520)), ((422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G036082P06AtanPositive : QI := ⟨((621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Rat) / (122737884521484375 * 2 ^ 520)), ((621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G036082P06AtanValue : QI := ⟨((1621966564519 : Rat) / 1099511627776), ((1621966564521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66d9636321f3da07 : q11EdgeS001G036082P06AtanSeries.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af93c151e578b3d5 : q11EdgeS001G036082P06AtanSeries.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanSeries_exact : atser q11EdgeS001G036082P06AtanRatio = q11EdgeS001G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P06AtanRatio q11EdgeS001G036082P06AtanDown q11EdgeS001G036082P06AtanUp q11EdgeS001G036082P06AtanH0 q11EdgeS001G036082P06AtanP6 q11EdgeS001G036082P06AtanSeries
    q11EdgeS001G036082P06AtanDown_exact q11EdgeS001G036082P06AtanUp_exact q11EdgeS001G036082P06AtanH0_exact q11EdgeS001G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06AtanDown = N3.frac (105463925735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P06AtanUp = N3.frac (13182990717) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G036082P06AtanH0 = N3.frac (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_224379d0b77e7bf9
  have hBridge7 : q11EdgeS001G036082P06AtanP6 = N3.frac (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9ed72f1c22fff01
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105463925735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105463925735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (105463925735 : Int) * (254863029753250808494161880019000714047043052867224696247573160610502483195987030349406117753056995375177091600583103049799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (26878855642493938641856995695391871695169319823936664180611988984605261148814661618792957904063068029469915251037188662739853742677265 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) = N3.frac (26878855642493938641856995695391871695169319823936664180611988984605261148814661618792957904063068029469915251037188662739853742677265) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105463925735 : Int) * (1893421041107706336804328852543239974154746370708920211288671785701438308207525618534352946571198884077901577734866267075644775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) = N3.frac (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat)) = N3.frac (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((26878855642493938641856995695391871695169319823936664180611988984605261148814661618792957904063068029469915251037188662739853742677265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) - ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat))) = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((26878855642493938641856995695391871695169319823936664180611988984605261148814661618792957904063068029469915251037188662739853742677265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (199687616064469523240920635331138026510539490638206340465388989854006324619482522801216938703463342000306685948869265511022476219037630615234375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (422429053642788471938548083513290667499748608198921261398906037670565699739178410442187249111939197764016155110568497474053918348687035291550833322964521955445 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) + ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat))) = N3.frac (422429053642788471938548083513290667499748608198921261398906037670565699739178410442187249111939197764016155110568497474053918348687035291550833322964521955445) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13182990717 : Int) * 1099511627776 - (105463925735 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P06AtanUp - q11EdgeS001G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((422429053642788471938548083513290667499748608198921261398906037670565699739178410442187249111939197764016155110568497474053918348687035291550833322964521955445 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) + ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P06AtanUp - q11EdgeS001G036082P06AtanDown)) = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P06AtanSeries.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66d9636321f3da07
  have hBridge52 : q11EdgeS001G036082P06AtanSeries.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af93c151e578b3d5
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) - ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat))) = q11EdgeS001G036082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanH0) + ((q11EdgeS001G036082P06AtanDown * q11EdgeS001G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P06AtanUp - q11EdgeS001G036082P06AtanDown)) = q11EdgeS001G036082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_be15b3c49a38c58a : q11EdgeS001G036082P06AtanShifted.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cfc642b740240a7 : q11EdgeS001G036082P06AtanShifted.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanShifted_exact : atanS q11EdgeS001G036082P06AtanReduced = q11EdgeS001G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P06AtanReduced q11EdgeS001G036082P06AtanRatio q11EdgeS001G036082P06AtanIndex q11EdgeS001G036082P06AtanSeries q11EdgeS001G036082P06AtanShifted
    q11EdgeS001G036082P06AtanIndex_exact q11EdgeS001G036082P06AtanRatio_exact q11EdgeS001G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06AtanSeries.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66d9636321f3da07
  have hBridge5 : q11EdgeS001G036082P06AtanSeries.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af93c151e578b3d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P06AtanSeries.lo) = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P06AtanSeries.hi) = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P06AtanShifted.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be15b3c49a38c58a
  have hBridge17 : q11EdgeS001G036082P06AtanShifted.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cfc642b740240a7
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P06AtanSeries.lo) = q11EdgeS001G036082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P06AtanSeries.hi) = q11EdgeS001G036082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_536102e5a96bf12d : q11EdgeS001G036082P06AtanPositive.lo = N3.frac (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12e3cc1f1d4433a9 : q11EdgeS001G036082P06AtanPositive.hi = N3.frac (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P06AtanPositive_exact : atanP q11EdgeS001G036082P06AtanMagnitude = q11EdgeS001G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P06AtanMagnitude q11EdgeS001G036082P06AtanReduced q11EdgeS001G036082P06AtanShifted q11EdgeS001G036082P06AtanPositive
    q11EdgeS001G036082P06AtanReduced_exact q11EdgeS001G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06AtanMagnitude = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (27391231796520824481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24763895474645824480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P06AtanShifted.lo = N3.frac (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be15b3c49a38c58a
  have hBridge24 : q11EdgeS001G036082P06AtanShifted.hi = N3.frac (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cfc642b740240a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (422429053646806162322804765515078783134492413234419707208515855541721434746216263870048287465034031718658869277451194734407168672353476836250077346153717411957 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P06AtanShifted.hi) = N3.frac (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (422429053642748933790567318547688965213953042869672174579759672815153552719187317189912591572424556810152869368852436750236042234115852841259463872102705549195 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P06AtanShifted.lo) = N3.frac (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P06AtanPositive.lo = N3.frac (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536102e5a96bf12d
  have hBridge46 : q11EdgeS001G036082P06AtanPositive.hi = N3.frac (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12e3cc1f1d4433a9
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P06AtanShifted.hi) = q11EdgeS001G036082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P06AtanShifted.lo) = q11EdgeS001G036082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P06AtanValue_exact : atanI q11EdgeS001G036082P06AtanArgument = q11EdgeS001G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P06AtanArgument q11EdgeS001G036082P06AtanMagnitude q11EdgeS001G036082P06AtanPositive q11EdgeS001G036082P06AtanValue
    q11EdgeS001G036082P06AtanMagnitude_exact q11EdgeS001G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06AtanArgument = N3.frac (27391231796520824481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (27391231796520824481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27391231796520824481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P06AtanPositive.lo = N3.frac (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536102e5a96bf12d
  have hBridge10 : q11EdgeS001G036082P06AtanPositive.hi = N3.frac (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12e3cc1f1d4433a9
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1621966564519 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 298459962594402581839403223427663159809948380719647696802867577985259242360693062860905837980169547118627133742793434772910663616200535940421102714077635428587535535676850176 rfl
  have hInt13 : (621467539773624214736761879856376983408315208870506691173388174508695362185195399598817895728185870809750900187531760754009666973568149913971055551112314843541536145702218651 : Int) * 1099511627776 < ((1621966564519 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122825408641830876831294290554048851080333450606094741603632021088713177236588552352571022902174317906691982504423546365975597301254914145542278786675055771412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P06AtanPositive.lo) = N3.frac (1621966564519) 1099511627776 := root129_rdn_cert (1621966564519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1621966564521 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302605840216151263727317778901565454634960887713089640767559008068946270950982179805998208904226563315476155957378046038306441325300452636477568193979219043696921888300204031 rfl
  have hInt17 : (621467539774011142203566854740301472875792400431804290518149125627620358292464270225273696841809626575304406614574434629323480881204765062107676403624684015087419032209888357 : Int) * 1099511627776 ≤ (1621966564521 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118679531020082194943379735080146556255320943612652797638940591005026148646299435407478651978117301709842960289838935100579819592154997449485813306773472156303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G036082P06AtanPositive.hi) = N3.frac (1621966564521) 1099511627776 := root129_rup_cert (1621966564521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P06AtanValue.lo = N3.frac (1621966564519) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P06AtanValue.hi = N3.frac (1621966564521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621966564519 : Int) * 1099511627776 = (1621966564519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P06AtanPositive.lo) = q11EdgeS001G036082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621966564521 : Int) * 1099511627776 = (1621966564521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P06AtanPositive.hi) = q11EdgeS001G036082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P06 : EV := ⟨⟨((-797788818435 : Rat) / 1099511627776), ((-779090643 : Rat) / 1073741824)⟩, ⟨((373110128851 : Rat) / 1099511627776), ((93277532213 : Rat) / 274877906944)⟩, ⟨((1621966564519 : Rat) / 1099511627776), ((1621966564521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P06AtU_exact : edge q11EdgeS001G036082P06U q11EdgeS001G036082Y = q11EdgeS001G036082P06 := by
  refine q11Edge082_exact q11EdgeS001G036082P06U q11EdgeS001G036082Y q11EdgeS001G036082P06LogArgument q11EdgeS001G036082P06AtanArgument q11EdgeS001G036082P06LogValue q11EdgeS001G036082P06AtanValue q11EdgeS001G036082P06
    q11EdgeS001G036082P06LogArgument_exact q11EdgeS001G036082P06AtanArgument_exact q11EdgeS001G036082P06LogValue_exact q11EdgeS001G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P06U = N3.frac (27391231796520824481) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (27391231796520824481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27391231796520824481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P06LogValue.lo = N3.frac (373110128851) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G036082P06LogValue.hi = N3.frac (93277532213) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373110128851 : Int) * (1099511627776 : Int) = (373110128851 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) = N3.frac (373110128851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93277532213 : Int) * (274877906944 : Int) = (93277532213 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) = N3.frac (93277532213) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P06AtanValue.lo = N3.frac (1621966564519) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P06AtanValue.hi = N3.frac (1621966564521) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373110128851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726401498925 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-726401498925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (861957540788929210969017548800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27391231796520824481 : Int) * (-726401498925 : Int) * (861957540788929210969017548800 : Int) = (-795881273375793900119009407317 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (-795881273375793900119009407317) (861957540788929210969017548800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1621966564519 : Int) * (538723462993080756855635968 : Int) = (106536291695689483463828125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.lo) = N3.frac (106536291695689483463828125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (861957540788929210969017548800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (861957540788929210969017548800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-795881273375793900119009407317 : Int) * 538723462993080756855635968 + (106536291695689483463828125 : Int) * 861957540788929210969017548800) * (861957540788929210969017548800 : Int) = (-625423206662690726576884407317 : Int) * 861957540788929210969017548800 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.lo)) = N3.frac (-625423206662690726576884407317) (861957540788929210969017548800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93277532213 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181600374731 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181600374731) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27391231796520824481 : Int) * (-181600374731 : Int) * (5387234629930807568556359680000 : Int) = (-4974257958591864067794678589611 : Int) * 19598645412518845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4974257958591864067794678589611) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1621966564521 : Int) * (538723462993080756855635968 : Int) = (106536291695820850279921875 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.hi) = N3.frac (106536291695820850279921875) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4974257958591864067794678589611 : Int) * 538723462993080756855635968 + (106536291695820850279921875 : Int) * 5387234629930807568556359680000) * (5387234629930807568556359680000 : Int) = (-3908895041633655564995459839611 : Int) * 5387234629930807568556359680000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.hi)) = N3.frac (-3908895041633655564995459839611) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (861957540788929210969017548800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-797788818435 : Int) * 861957540788929210969017548800 ≤ (-625423206662690726576884407317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557423601219032546224277291008 rfl
  have hInt80 : (-625423206662690726576884407317 : Int) * 1099511627776 < ((-797788818435 : Int)+1) * 861957540788929210969017548800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304533939569896664744740257791 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.lo))) = N3.frac (-797788818435) 1099511627776 := root129_rdn_cert (-797788818435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5387234629930807568556359680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-797788818432 : Int)-1) * 5387234629930807568556359680000 < (-3908895041633655564995459839611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683066130592818374635488804863 rfl
  have hInt84 : (-3908895041633655564995459839611 : Int) * 1099511627776 ≤ (-797788818432 : Int) * 5387234629930807568556359680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3704168499337989193920870875136 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.hi))) = N3.frac (-797788818432) 1099511627776 := root129_rup_cert (-797788818432 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P06.g.lo = N3.frac (-797788818435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-797788818435 : Int) * 1099511627776 = (-797788818435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.lo))) = q11EdgeS001G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P06.g.hi = N3.frac (-779090643) (1073741824) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-797788818432 : Int) * 1073741824 = (-779090643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P06AtanValue.hi))) = q11EdgeS001G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P06.l.lo = N3.frac (373110128851) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373110128851 : Int) * 1099511627776 = (373110128851 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.lo) = q11EdgeS001G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P06.l.hi = N3.frac (93277532213) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93277532213 : Int) * 274877906944 = (93277532213 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P06LogValue.hi) = q11EdgeS001G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P06.a.lo = N3.frac (1621966564519) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1621966564519 : Int) * 1099511627776 = (1621966564519 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P06AtanValue.lo = q11EdgeS001G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P06.a.hi = N3.frac (1621966564521) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1621966564521 : Int) * 1099511627776 = (1621966564521 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P06AtanValue.hi = q11EdgeS001G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P06_exact : edge (q11EdgeS001G036082X - pinnedEdge 6) q11EdgeS001G036082Y = q11EdgeS001G036082P06 := by
  rw [q11EdgeS001G036082P06U_exact]
  exact q11EdgeS001G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
