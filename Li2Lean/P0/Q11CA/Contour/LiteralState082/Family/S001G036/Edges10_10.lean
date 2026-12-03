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
def q11EdgeS001G036082F01U : Rat := ((76387845327817936981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082F01LogArgument : Rat := ((5842005809974880277716907321478887394361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082F01AtanArgument : Rat := ((76387845327817936981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082F01U_exact : q11EdgeS001G036082X + frequencyEdge 1 = q11EdgeS001G036082F01U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 2 + (3 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (76387845327817936981 : Int) * 19598645412518845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G036082X + frequencyEdge 1) = N3.frac (76387845327817936981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082F01U = N3.frac (76387845327817936981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76387845327817936981 : Int) * 19598645412518845000 = (76387845327817936981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X + frequencyEdge 1) = q11EdgeS001G036082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082F01LogArgument_exact : q11EdgeS001G036082F01U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082F01LogArgument := by
  have hBridge1 : q11EdgeS001G036082F01U = N3.frac (76387845327817936981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76387845327817936981 : Int) * (76387845327817936981 : Int) * (384106902005645968101847480134025000000 : Int) = (5835102913826636624113391696478887394361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082F01U * q11EdgeS001G036082F01U) = N3.frac (5835102913826636624113391696478887394361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01U ^ 2) = (q11EdgeS001G036082F01U * q11EdgeS001G036082F01U) := pow_two q11EdgeS001G036082F01U
  have hBridge8 : (q11EdgeS001G036082F01U ^ 2) = N3.frac (5835102913826636624113391696478887394361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5835102913826636624113391696478887394361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082F01U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082F01LogArgument = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 = (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082F01U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082F01AtanArgument_exact : q11EdgeS001G036082F01U / q11EdgeS001G036082Y = q11EdgeS001G036082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G036082F01U = N3.frac (76387845327817936981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76387845327817936981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (76387845327817936981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082F01U / q11EdgeS001G036082Y) = N3.frac (76387845327817936981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082F01AtanArgument = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (76387845327817936981 : Int) * 2627336321875000000 = (76387845327817936981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082F01U / q11EdgeS001G036082Y) = q11EdgeS001G036082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082F01LogK : Int := 4
def q11EdgeS001G036082F01LogDown : Rat := ((1045176694961 : Rat) / 1099511627776)
def q11EdgeS001G036082F01LogUp : Rat := ((522588347481 : Rat) / 549755813888)
def q11EdgeS001G036082F01LogY : Rat := ((-54334932815 : Rat) / 2144688322737)
theorem q11EdgeS001G036082F01LogK_exact : logRed q11EdgeS001G036082F01LogArgument = q11EdgeS001G036082F01LogK := by
  have hBridge1 : q11EdgeS001G036082F01LogArgument = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-151673069212358032113401076163755880759 : Int) * 5842005809974880277716907321478887394361 + (2306844649051095131651023832969664712725 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082F01LogArgument.num = (5842005809974880277716907321478887394361 : Int) ∧ q11EdgeS001G036082F01LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-151673069212358032113401076163755880759) (2306844649051095131651023832969664712725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5842005809974880277716907321478887394361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5842005809974880277716907321478887394361 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5842005809974880277716907321478887394361 = 132 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5842005809974880277716907321478887394361 : Int) * 1 * (6145710432090335489629559682144400000000 : Int) = (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082F01LogArgument / pow2z (4 : Int)) = N3.frac (5842005809974880277716907321478887394361) (6145710432090335489629559682144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6145710432090335489629559682144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145710432090335489629559682144399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5842005809974880277716907321478887394361 : Int) * 3 ≤ (4 : Int) * 6145710432090335489629559682144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7056824298436701125367516764140937816917 rfl
  have hBridge42 : (q11EdgeS001G036082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6145710432090335489629559682144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145710432090335489629559682144399999999 rfl
  have hInt45 : (2 : Int) * 6145710432090335489629559682144400000000 ≤ (5842005809974880277716907321478887394361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5234596565743969853891602600147862183083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G036082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5842005809974880277716907321478887394361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G036082F01LogDown_exact : rdn (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK) = q11EdgeS001G036082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogArgument = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6145710432090335489629559682144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5842005809974880277716907321478887394361 : Int) * 1 * (6145710432090335489629559682144400000000 : Int) = (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK) = N3.frac (5842005809974880277716907321478887394361) (6145710432090335489629559682144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6145710432090335489629559682144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045176694961 : Int) * 6145710432090335489629559682144400000000 ≤ (5842005809974880277716907321478887394361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2813870182528831162401929436901953371136 rfl
  have hInt18 : (5842005809974880277716907321478887394361 : Int) * 1099511627776 < ((1045176694961 : Int)+1) * 6145710432090335489629559682144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3331840249561504327227630245242446628863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK)) = N3.frac (1045176694961) 1099511627776 := root129_rdn_cert (1045176694961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F01LogDown = N3.frac (1045176694961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045176694961 : Int) * 1099511627776 = (1045176694961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK)) = q11EdgeS001G036082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F01LogUp_exact : rup (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK) = q11EdgeS001G036082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G036082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogArgument = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6145710432090335489629559682144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5842005809974880277716907321478887394361 : Int) * 1 * (6145710432090335489629559682144400000000 : Int) = (5842005809974880277716907321478887394361 : Int) * 384106902005645968101847480134025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK) = N3.frac (5842005809974880277716907321478887394361) (6145710432090335489629559682144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6145710432090335489629559682144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045176694962 : Int)-1) * 6145710432090335489629559682144400000000 < (5842005809974880277716907321478887394361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2813870182528831162401929436901953371135 rfl
  have hInt18 : (5842005809974880277716907321478887394361 : Int) * 1099511627776 ≤ (1045176694962 : Int) * 6145710432090335489629559682144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3331840249561504327227630245242446628864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK)) = N3.frac (1045176694962) 1099511627776 := root129_rup_cert (1045176694962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F01LogUp = N3.frac (522588347481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045176694962 : Int) * 549755813888 = (522588347481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082F01LogArgument / pow2z q11EdgeS001G036082F01LogK)) = q11EdgeS001G036082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F01LogY_exact : logCoordinate q11EdgeS001G036082F01LogDown = q11EdgeS001G036082F01LogY := by
  have hBridge1 : q11EdgeS001G036082F01LogDown = N3.frac (1045176694961) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045176694961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54334932815 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082F01LogDown - (1 : Rat)) = N3.frac (-54334932815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045176694961 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144688322737 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082F01LogDown + (1 : Rat)) = N3.frac (2144688322737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54334932815 : Int) * 1099511627776 * (2144688322737 : Int) = (-54334932815 : Int) * 1099511627776 * (2144688322737 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082F01LogDown - (1 : Rat)) / (q11EdgeS001G036082F01LogDown + (1 : Rat))) = N3.frac (-54334932815) (2144688322737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082F01LogDown = ((q11EdgeS001G036082F01LogDown - (1 : Rat)) / (q11EdgeS001G036082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082F01LogDown = N3.frac (-54334932815) (2144688322737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt23 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54334932815 : Int) * 2144688322737 = (-54334932815 : Int) * 2144688322737 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082F01LogDown = q11EdgeS001G036082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082F01LogH0 : Rat := ((52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716 : Rat) / 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791)
def q11EdgeS001G036082F01LogH1 : Rat := ((3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933 : Rat) / 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839)
def q11EdgeS001G036082F01LogH2 : Rat := ((2498928062391416368752713932862833079834076296548810817735336718255485825056 : Rat) / 12488911780246308252137678818108371102139785366053791897902524528410199542155)
def q11EdgeS001G036082F01LogH3 : Rat := ((77614889595298341531180184682405835567670532504957 : Rat) / 543032995962889601480565182929165688819473018548399)
def q11EdgeS001G036082F01LogH4 : Rat := ((1874931058623889039159292 : Rat) / 16865522672842969660960953)
def q11EdgeS001G036082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F01LogP1 : Rat := ((2952284924010563824225 : Rat) / 4599688001684446271171169)
def q11EdgeS001G036082F01LogP2 : Rat := ((8715986272540060613998618562182256696850625 : Rat) / 21157129712839854603138903231006455408550896826561)
def q11EdgeS001G036082F01LogP3 : Rat := ((25732074870303050283684931082554359967293854059636859113581390625 : Rat) / 97316195690230973393280614167078216380310015839380196607032658662936619809)
def q11EdgeS001G036082F01LogP4 : Rat := ((75968416703106779779611366296682420339148121640823965098947149636149400620793562890625 : Rat) / 447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721)
def q11EdgeS001G036082F01LogP5 : Rat := ((224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625 : Rat) / 2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849)
def q11EdgeS001G036082F01LogP6 : Rat := ((662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625 : Rat) / 9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481)
theorem q11EdgeS001G036082F01LogH6_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 6 0 = q11EdgeS001G036082F01LogH6 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082F01LogH5_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 5 1 = q11EdgeS001G036082F01LogH5 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4599688001684446271171169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH6)) = q11EdgeS001G036082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 5 0 q11EdgeS001G036082F01LogH6 q11EdgeS001G036082F01LogH5 q11EdgeS001G036082F01LogH6_exact hBridge32
theorem q11EdgeS001G036082F01LogH4_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 4 2 = q11EdgeS001G036082F01LogH4 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH4 = N3.frac (1874931058623889039159292) (16865522672842969660960953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50596568018528908982882859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (1 : Int) * (50596568018528908982882859 : Int) = (2952284924010563824225 : Int) * 4599688001684446271171169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH5) = N3.frac (2952284924010563824225) (50596568018528908982882859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50596568018528908982882859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16865522672842969660960953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50596568018528908982882859 + (2952284924010563824225 : Int) * 9) * (16865522672842969660960953 : Int) = (1874931058623889039159292 : Int) * 9 * 50596568018528908982882859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH5)) = N3.frac (1874931058623889039159292) (16865522672842969660960953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16865522672842969660960953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16865522672842969660960953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1874931058623889039159292 : Int) * 16865522672842969660960953 = (1874931058623889039159292 : Int) * 16865522672842969660960953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH5)) = q11EdgeS001G036082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 4 1 q11EdgeS001G036082F01LogH5 q11EdgeS001G036082F01LogH4 q11EdgeS001G036082F01LogH5_exact hBridge32
theorem q11EdgeS001G036082F01LogH3_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 3 3 = q11EdgeS001G036082F01LogH3 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH3 = N3.frac (77614889595298341531180184682405835567670532504957) (543032995962889601480565182929165688819473018548399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH4 = N3.frac (1874931058623889039159292) (16865522672842969660960953) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16865522672842969660960953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77576142280412800211509311847023669831353288364057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (1874931058623889039159292 : Int) * (77576142280412800211509311847023669831353288364057 : Int) = (5535330697934474238696119340309390902463448700 : Int) * 4599688001684446271171169 * 16865522672842969660960953 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH4) = N3.frac (5535330697934474238696119340309390902463448700) (77576142280412800211509311847023669831353288364057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77576142280412800211509311847023669831353288364057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543032995962889601480565182929165688819473018548399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77576142280412800211509311847023669831353288364057 + (5535330697934474238696119340309390902463448700 : Int) * 7) * (543032995962889601480565182929165688819473018548399 : Int) = (77614889595298341531180184682405835567670532504957 : Int) * 7 * 77576142280412800211509311847023669831353288364057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH4)) = N3.frac (77614889595298341531180184682405835567670532504957) (543032995962889601480565182929165688819473018548399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543032995962889601480565182929165688819473018548399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543032995962889601480565182929165688819473018548399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77614889595298341531180184682405835567670532504957 : Int) * 543032995962889601480565182929165688819473018548399 = (77614889595298341531180184682405835567670532504957 : Int) * 543032995962889601480565182929165688819473018548399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH4)) = q11EdgeS001G036082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 3 2 q11EdgeS001G036082F01LogH4 q11EdgeS001G036082F01LogH3 q11EdgeS001G036082F01LogH4_exact hBridge32
theorem q11EdgeS001G036082F01LogH2_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 2 4 = q11EdgeS001G036082F01LogH2 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH2 = N3.frac (2498928062391416368752713932862833079834076296548810817735336718255485825056) (12488911780246308252137678818108371102139785366053791897902524528410199542155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH3 = N3.frac (77614889595298341531180184682405835567670532504957) (543032995962889601480565182929165688819473018548399) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543032995962889601480565182929165688819473018548399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2497782356049261650427535763621674220427957073210758379580504905682039908431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (77614889595298341531180184682405835567670532504957 : Int) * (2497782356049261650427535763621674220427957073210758379580504905682039908431 : Int) = (229141268430943665035633848231771881223844667610487630966362514689183325 : Int) * 4599688001684446271171169 * 543032995962889601480565182929165688819473018548399 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH3) = N3.frac (229141268430943665035633848231771881223844667610487630966362514689183325) (2497782356049261650427535763621674220427957073210758379580504905682039908431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2497782356049261650427535763621674220427957073210758379580504905682039908431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12488911780246308252137678818108371102139785366053791897902524528410199542155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2497782356049261650427535763621674220427957073210758379580504905682039908431 + (229141268430943665035633848231771881223844667610487630966362514689183325 : Int) * 5) * (12488911780246308252137678818108371102139785366053791897902524528410199542155 : Int) = (2498928062391416368752713932862833079834076296548810817735336718255485825056 : Int) * 5 * 2497782356049261650427535763621674220427957073210758379580504905682039908431 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH3)) = N3.frac (2498928062391416368752713932862833079834076296548810817735336718255485825056) (12488911780246308252137678818108371102139785366053791897902524528410199542155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12488911780246308252137678818108371102139785366053791897902524528410199542155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12488911780246308252137678818108371102139785366053791897902524528410199542155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2498928062391416368752713932862833079834076296548810817735336718255485825056 : Int) * 12488911780246308252137678818108371102139785366053791897902524528410199542155 = (2498928062391416368752713932862833079834076296548810817735336718255485825056 : Int) * 12488911780246308252137678818108371102139785366053791897902524528410199542155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH3)) = q11EdgeS001G036082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 2 3 q11EdgeS001G036082F01LogH3 q11EdgeS001G036082F01LogH2 q11EdgeS001G036082F01LogH3_exact hBridge32
theorem q11EdgeS001G036082F01LogH1_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 1 5 = q11EdgeS001G036082F01LogH1 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH1 = N3.frac (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933) (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH2 = N3.frac (2498928062391416368752713932862833079834076296548810817735336718255485825056) (12488911780246308252137678818108371102139785366053791897902524528410199542155) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12488911780246308252137678818108371102139785366053791897902524528410199542155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (2498928062391416368752713932862833079834076296548810817735336718255485825056 : Int) * (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) = (1475509528957021633855496956748796342800220658291537996298025405396128198254273911328374136956320 : Int) * 4599688001684446271171169 * 12488911780246308252137678818108371102139785366053791897902524528410199542155 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH2) = N3.frac (1475509528957021633855496956748796342800220658291537996298025405396128198254273911328374136956320) (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 + (1475509528957021633855496956748796342800220658291537996298025405396128198254273911328374136956320 : Int) * 3) * (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) = (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933 : Int) * 3 * 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH2)) = N3.frac (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933) (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933 : Int) * 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 = (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933 : Int) * 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH2)) = q11EdgeS001G036082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 1 4 q11EdgeS001G036082F01LogH2 q11EdgeS001G036082F01LogH1 q11EdgeS001G036082F01LogH2_exact hBridge32
theorem q11EdgeS001G036082F01LogH0_exact : hsum (q11EdgeS001G036082F01LogY ^ 2) 0 6 = q11EdgeS001G036082F01LogH0 := by
  have hBridge1 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt2 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge6 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge8 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F01LogH0 = N3.frac (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716) (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F01LogH1 = N3.frac (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933) (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839) := rfl
  have hInt19 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2952284924010563824225 : Int) * (3831148687508589154359204533280087360277975713545861358066385486217931833557888876454817874099364933 : Int) * (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) = (11310642511774466462239268613239650212352018153906209852590273092996443012830130003157594871322236606846543963336340901925 : Int) * 4599688001684446271171169 * 11489019533938896398176047108970015691805526478662709460210262382437607116078903807630468499887225839 := rfl
  have hBridge23 : ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH1) = N3.frac (11310642511774466462239268613239650212352018153906209852590273092996443012830130003157594871322236606846543963336340901925) (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 + (11310642511774466462239268613239650212352018153906209852590273092996443012830130003157594871322236606846543963336340901925 : Int) * 1) * (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) = (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716 : Int) * 1 * 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH1)) = N3.frac (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716) (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716 : Int) * 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 = (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716 : Int) * 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F01LogY ^ 2) * q11EdgeS001G036082F01LogH1)) = q11EdgeS001G036082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 0 5 q11EdgeS001G036082F01LogH1 q11EdgeS001G036082F01LogH0 q11EdgeS001G036082F01LogH1_exact hBridge32
theorem q11EdgeS001G036082F01LogP0_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F01LogP0 := by
  have hBridge1 : q11EdgeS001G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082F01LogP1_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F01LogP1 := by
  have hBridge1 : q11EdgeS001G036082F01LogP1 = N3.frac (2952284924010563824225) (4599688001684446271171169) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2952284924010563824225 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 1 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP0 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2952284924010563824225 : Int) * 4599688001684446271171169 = (2952284924010563824225 : Int) * 4599688001684446271171169 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP0 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 0 q11EdgeS001G036082F01LogP0 q11EdgeS001G036082F01LogP1 q11EdgeS001G036082F01LogP0_exact hBridge19
theorem q11EdgeS001G036082F01LogP2_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F01LogP2 := by
  have hBridge1 : q11EdgeS001G036082F01LogP2 = N3.frac (8715986272540060613998618562182256696850625) (21157129712839854603138903231006455408550896826561) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP1 = N3.frac (2952284924010563824225) (4599688001684446271171169) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21157129712839854603138903231006455408550896826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2952284924010563824225 : Int) * (2952284924010563824225 : Int) * (21157129712839854603138903231006455408550896826561 : Int) = (8715986272540060613998618562182256696850625 : Int) * 4599688001684446271171169 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP1 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (8715986272540060613998618562182256696850625) (21157129712839854603138903231006455408550896826561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21157129712839854603138903231006455408550896826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21157129712839854603138903231006455408550896826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8715986272540060613998618562182256696850625 : Int) * 21157129712839854603138903231006455408550896826561 = (8715986272540060613998618562182256696850625 : Int) * 21157129712839854603138903231006455408550896826561 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP1 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 1 q11EdgeS001G036082F01LogP1 q11EdgeS001G036082F01LogP2 q11EdgeS001G036082F01LogP1_exact hBridge19
theorem q11EdgeS001G036082F01LogP3_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F01LogP3 := by
  have hBridge1 : q11EdgeS001G036082F01LogP3 = N3.frac (25732074870303050283684931082554359967293854059636859113581390625) (97316195690230973393280614167078216380310015839380196607032658662936619809) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP2 = N3.frac (8715986272540060613998618562182256696850625) (21157129712839854603138903231006455408550896826561) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (21157129712839854603138903231006455408550896826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97316195690230973393280614167078216380310015839380196607032658662936619809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8715986272540060613998618562182256696850625 : Int) * (2952284924010563824225 : Int) * (97316195690230973393280614167078216380310015839380196607032658662936619809 : Int) = (25732074870303050283684931082554359967293854059636859113581390625 : Int) * 21157129712839854603138903231006455408550896826561 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP2 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (25732074870303050283684931082554359967293854059636859113581390625) (97316195690230973393280614167078216380310015839380196607032658662936619809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97316195690230973393280614167078216380310015839380196607032658662936619809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97316195690230973393280614167078216380310015839380196607032658662936619809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25732074870303050283684931082554359967293854059636859113581390625 : Int) * 97316195690230973393280614167078216380310015839380196607032658662936619809 = (25732074870303050283684931082554359967293854059636859113581390625 : Int) * 97316195690230973393280614167078216380310015839380196607032658662936619809 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP2 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 2 q11EdgeS001G036082F01LogP2 q11EdgeS001G036082F01LogP3 q11EdgeS001G036082F01LogP2_exact hBridge19
theorem q11EdgeS001G036082F01LogP4_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F01LogP4 := by
  have hBridge1 : q11EdgeS001G036082F01LogP4 = N3.frac (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625) (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP3 = N3.frac (25732074870303050283684931082554359967293854059636859113581390625) (97316195690230973393280614167078216380310015839380196607032658662936619809) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (97316195690230973393280614167078216380310015839380196607032658662936619809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25732074870303050283684931082554359967293854059636859113581390625 : Int) * (2952284924010563824225 : Int) * (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 : Int) = (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625 : Int) * 97316195690230973393280614167078216380310015839380196607032658662936619809 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP3 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625) (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625 : Int) * 447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 = (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625 : Int) * 447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP3 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 3 q11EdgeS001G036082F01LogP3 q11EdgeS001G036082F01LogP4 q11EdgeS001G036082F01LogP3_exact hBridge19
theorem q11EdgeS001G036082F01LogP5_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F01LogP5 := by
  have hBridge1 : q11EdgeS001G036082F01LogP5 = N3.frac (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625) (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP4 = N3.frac (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625) (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75968416703106779779611366296682420339148121640823965098947149636149400620793562890625 : Int) * (2952284924010563824225 : Int) * (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 : Int) = (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625 : Int) * 447624137685931028500365471778052559420994538129715952995205027887179498029048200297290980515086721 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP4 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625) (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625 : Int) * 2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 = (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625 : Int) * 2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP4 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 4 q11EdgeS001G036082F01LogP4 q11EdgeS001G036082F01LogP5 q11EdgeS001G036082F01LogP4_exact hBridge19
theorem q11EdgeS001G036082F01LogP6_exact : (q11EdgeS001G036082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F01LogP6 := by
  have hBridge1 : q11EdgeS001G036082F01LogP6 = N3.frac (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625) (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481) := rfl
  have hBridge2 : q11EdgeS001G036082F01LogP5 = N3.frac (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625) (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849) := rfl
  have hBridge3 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hInt4 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge8 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge10 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge9.trans hBridge8
  have hInt11 : (2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224280411333534446906237853329734819495468208812233060742776421095048773285726131612235217515888045400390625 : Int) * (2952284924010563824225 : Int) * (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 : Int) = (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625 : Int) * 2058931375378323530232065522296045490229110955898274559808108189721434630993483421910148473751645244470306486273854269946849 * 4599688001684446271171169 := rfl
  have hBridge15 : (q11EdgeS001G036082F01LogP5 * (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625) (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625 : Int) * 9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 = (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625 : Int) * 9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 := rfl
  have hBridge19 : (q11EdgeS001G036082F01LogP5 * (q11EdgeS001G036082F01LogY ^ 2)) = q11EdgeS001G036082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01LogY ^ 2) 5 q11EdgeS001G036082F01LogP5 q11EdgeS001G036082F01LogP6 q11EdgeS001G036082F01LogP5_exact hBridge19
def q11EdgeS001G036082F01LogPositive : QI := ⟨((2992770125735 : Rat) / 1099511627776), ((2992770125737 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F01LogPositive_exact : logPos q11EdgeS001G036082F01LogArgument q11EdgeS001G036082F01LogK = q11EdgeS001G036082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082F01LogArgument q11EdgeS001G036082F01LogK q11EdgeS001G036082F01LogDown q11EdgeS001G036082F01LogUp q11EdgeS001G036082F01LogY q11EdgeS001G036082F01LogH0 q11EdgeS001G036082F01LogP6 q11EdgeS001G036082F01LogPositive
    q11EdgeS001G036082F01LogDown_exact q11EdgeS001G036082F01LogUp_exact q11EdgeS001G036082F01LogY_exact q11EdgeS001G036082F01LogH0_exact q11EdgeS001G036082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01LogDown = N3.frac (1045176694961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082F01LogUp = N3.frac (522588347481) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082F01LogY = N3.frac (-54334932815) (2144688322737) := rfl
  have hBridge7 : q11EdgeS001G036082F01LogH0 = N3.frac (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716) (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791) := rfl
  have hBridge8 : q11EdgeS001G036082F01LogP6 = N3.frac (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625) (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045176694961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045176694960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144688322737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144688322736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54334932815 : Int) * 1 < (0 : Int) * 2144688322737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54334932814 rfl
  have hBridge16 : q11EdgeS001G036082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082F01LogY) = N3.frac (54334932815) (2144688322737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54334932815) (2144688322737))
  have hInt18 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54334932815 : Int) * (52857215943888745075751921007545073899426199886209619911594033809276485305178904625696968421163550178011379691658929269537716 : Int) * (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) = (-2871993277099141773525642713552148698409532637867960342903148066581876352816230554392537501713098123049129605851743337755168824968550540 : Int) * 2144688322737 * 52845905301376970609289681738931834249213847868055713701741443536183488862166074495693810826292227941404533147695592928635791 := rfl
  have hBridge22 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0) = N3.frac (-2871993277099141773525642713552148698409532637867960342903148066581876352816230554392537501713098123049129605851743337755168824968550540) (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2871993277099141773525642713552148698409532637867960342903148066581876352816230554392537501713098123049129605851743337755168824968550540 : Int) * (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) = (-5743986554198283547051285427104297396819065275735920685806296133163752705632461108785075003426196246098259211703486675510337649937101080 : Int) * 1 * 113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) = N3.frac (-5743986554198283547051285427104297396819065275735920685806296133163752705632461108785075003426196246098259211703486675510337649937101080) (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20311146247639074061629624631876301727610150491225923151207139961390503697758131503540933322401423489040316106499329839611544656113428186440424398735032646688497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54334932815 : Int) * (662139677130881742078402611688599400252948728796651841347243095985008502467065880010434133169857875604593268354826046308837890625 : Int) * (20311146247639074061629624631876301727610150491225923151207139961390503697758131503540933322401423489040316106499329839611544656113428186440424398735032646688497 : Int) = (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 2144688322737 * 9470441943619329479979412507441943682866492521962507409279758273776492288833778937632709432623150468759373517502498695105126383870406527782611196481 := rfl
  have hBridge32 : ((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) = N3.frac (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375) (20311146247639074061629624631876301727610150491225923151207139961390503697758131503540933322401423489040316106499329839611544656113428186440424398735032646688497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144688322737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54334932815 : Int) * (-54334932815 : Int) * (4599688001684446271171169 : Int) = (2952284924010563824225 : Int) * 2144688322737 * 2144688322737 := rfl
  have hBridge37 : (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) = N3.frac (2952284924010563824225) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082F01LogY ^ 2) = (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogY) := pow_two q11EdgeS001G036082F01LogY
  have hBridge39 : (q11EdgeS001G036082F01LogY ^ 2) = N3.frac (2952284924010563824225) (4599688001684446271171169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4599688001684446271171169 - (2952284924010563824225 : Int) * 1) * (4599688001684446271171169 : Int) = (4596735716760435707346944 : Int) * 1 * 4599688001684446271171169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2)) = N3.frac (4596735716760435707346944) (4599688001684446271171169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20311146247639074061629624631876301727610150491225923151207139961390503697758131503540933322401423489040316106499329839611544656113428186440424398735032646688497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4599688001684446271171169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20298109648018769571258742185336036382606628060097018646197765178802193749631973687112994670357625586770543077964695772920560339547464631445311096204976373891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4596735716760435707346944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 4599688001684446271171169 * (20298109648018769571258742185336036382606628060097018646197765178802193749631973687112994670357625586770543077964695772920560339547464631445311096204976373891072 : Int) = (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 20311146247639074061629624631876301727610150491225923151207139961390503697758131503540933322401423489040316106499329839611544656113428186440424398735032646688497 * (4596735716760435707346944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))) = N3.frac (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375) (20298109648018769571258742185336036382606628060097018646197765178802193749631973687112994670357625586770543077964695772920560339547464631445311096204976373891072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20298109648018769571258742185336036382606628060097018646197765178802193749631973687112994670357625586770543077964695772920560339547464631445311096204976373891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * (10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 : Int) = (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 1 * 20298109648018769571258742185336036382606628060097018646197765178802193749631973687112994670357625586770543077964695772920560339547464631445311096204976373891072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2)))) = N3.frac (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375) (10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G036082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G036082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522588347481 : Int) * 1099511627776 - (1045176694961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045176694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045176694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045176694961 : Int) = (1 : Int) * 1099511627776 * (1045176694961 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) / q11EdgeS001G036082F01LogDown) = N3.frac (1) (1045176694961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5743986554198283547051285427104297396819065275735920685806296133163752705632461108785075003426196246098259211703486675510337649937101080 : Int) * 10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 - (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967) * (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) = (-5657911746487489758601232773187750391381021093973469319827069666751107298861138931657954958394830291746664360781278976175342575389085705248888461717630017760165 : Int) * 113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 * 10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) = N3.frac (-5657911746487489758601232773187750391381021093973469319827069666751107298861138931657954958394830291746664360781278976175342575389085705248888461717630017760165) (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5657911746487489758601232773187750391381021093973469319827069666751107298861138931657954958394830291746664360781278976175342575389085705248888461717630017760165 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) * (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Int) = (144897838909326008941465323968190245189265176591872205313173776367408211984111857336168280969835233591303430391591021397915805368735625273847904108245704944994802451339989570839 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogK : Rat) * L2.lo)) = N3.frac (144897838909326008941465323968190245189265176591872205313173776367408211984111857336168280969835233591303430391591021397915805368735625273847904108245704944994802451339989570839) (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5743986554198283547051285427104297396819065275735920685806296133163752705632461108785075003426196246098259211703486675510337649937101080 : Int) * 10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 + (35977314871052251417540164368620582114193263184805733596548492705818033228751786340545790124766990654074202741460738807202785527835693359375 : Int) * 113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967) * (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) = (-5657911746487489757809731846024600860195137477863816513314817876685381159737072092129958227362290992254656978036405181785710115076949451490427180105244763853915 : Int) * 113337996004328511592595632479630253109921339044974291900257326013658556898071878886912952270152450404269774512539780294762612337337279967 * 10149054824009384785629371092668018191303314030048509323098882589401096874815986843556497335178812793385271538982347886460280169773732315722655548102488186945536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) = N3.frac (-5657911746487489757809731846024600860195137477863816513314817876685381159737072092129958227362290992254656978036405181785710115076949451490427180105244763853915) (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045176694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5657911746487489757809731846024600860195137477863816513314817876685381159737072092129958227362290992254656978036405181785710115076949451490427180105244763853915 : Int) * 1045176694961 + (1 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) * (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) = (-5657911746380675662544941252547724765895171893784241229530254503291674098515460524326469548901604946105365736398970522612922323000508438080257089204063844799579 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 * 1045176694961 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) / q11EdgeS001G036082F01LogDown)) = N3.frac (-5657911746380675662544941252547724765895171893784241229530254503291674098515460524326469548901604946105365736398970522612922323000508438080257089204063844799579) (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5657911746380675662544941252547724765895171893784241229530254503291674098515460524326469548901604946105365736398970522612922323000508438080257089204063844799579 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896) * (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Int) = (144897838909376941871697777282445215051274960111744213107894502848264901251538362063181455824106706887830236511095080339028024320964076322781354664039281373814641377710853237481 : Int) * 111639603064103232641923082019348200104336454330533602554087708483412065622975855279121470686966940727237986928805826751063081867511055472949211029127370056400896 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) / q11EdgeS001G036082F01LogDown)) + ((q11EdgeS001G036082F01LogK : Rat) * L2.hi)) = N3.frac (144897838909376941871697777282445215051274960111744213107894502848264901251538362063181455824106706887830236511095080339028024320964076322781354664039281373814641377710853237481) (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992770125735 : Int) * 53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 ≤ (144897838909326008941465323968190245189265176591872205313173776367408211984111857336168280969835233591303430391591021397915805368735625273847904108245704944994802451339989570839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37971321847178262623427616302935852206659049630108840525621982183689413157506073902195801656312723611150422053276941677685556494266053366570876348625033852386965436052552024064 rfl
  have hInt115 : (144897838909326008941465323968190245189265176591872205313173776367408211984111857336168280969835233591303430391591021397915805368735625273847904108245704944994802451339989570839 : Int) * 1099511627776 < ((2992770125735 : Int)+1) * 53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15262589220833609020555786912161670578688151874852937425660380031072352142756308261386747766412448778470352658716193179045420500968939363068754459789124995613034563947447975935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogK : Rat) * L2.lo))) = N3.frac (2992770125735) 1099511627776 := root129_rdn_cert (2992770125735 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992770125737 : Int)-1) * 53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 < (144897838909376941871697777282445215051274960111744213107894502848264901251538362063181455824106706887830236511095080339028024320964076322781354664039281373814641377710853237481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40738759806452576597852190764037510193161981675893094866346139375272834701658094356352443099492874895795475522626594868975974930983909933938372236576971580543487804573803872255 rfl
  have hInt119 : (144897838909376941871697777282445215051274960111744213107894502848264901251538362063181455824106706887830236511095080339028024320964076322781354664039281373814641377710853237481 : Int) * 1099511627776 ≤ (2992770125737 : Int) * 53233911068011871643983403215097522785347201504961777951282362214761765300262382163582549422725172389620774711993134856730976995234992729639630808414158848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12495151261559295046131212451060012592185219829068683084936222839488930598604287807230106323232297493825299189366539987755002064251082795701258571837187267456512195426196127744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) / q11EdgeS001G036082F01LogDown)) + ((q11EdgeS001G036082F01LogK : Rat) * L2.hi))) = N3.frac (2992770125737) 1099511627776 := root129_rup_cert (2992770125737 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082F01LogPositive.lo = N3.frac (2992770125735) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G036082F01LogPositive.hi = N3.frac (2992770125737) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992770125735 : Int) * 1099511627776 = (2992770125735 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogK : Rat) * L2.lo))) = q11EdgeS001G036082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992770125737 : Int) * 1099511627776 = (2992770125737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082F01LogY * q11EdgeS001G036082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F01LogY) * q11EdgeS001G036082F01LogP6) / ((1 : Rat) - (q11EdgeS001G036082F01LogY ^ 2))))) + ((q11EdgeS001G036082F01LogUp - q11EdgeS001G036082F01LogDown) / q11EdgeS001G036082F01LogDown)) + ((q11EdgeS001G036082F01LogK : Rat) * L2.hi))) = q11EdgeS001G036082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082F01LogValue : QI := ⟨((2992770125735 : Rat) / 1099511627776), ((2992770125737 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F01LogValue_exact : logI q11EdgeS001G036082F01LogArgument = q11EdgeS001G036082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082F01LogArgument q11EdgeS001G036082F01LogK q11EdgeS001G036082F01LogPositive q11EdgeS001G036082F01LogValue q11EdgeS001G036082F01LogK_exact q11EdgeS001G036082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01LogArgument = N3.frac (5842005809974880277716907321478887394361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (5842005809974880277716907321478887394361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5842005809974880277716907321478887394360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F01LogPositive.lo = N3.frac (2992770125735) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082F01LogPositive.hi = N3.frac (2992770125737) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082F01LogValue.lo = N3.frac (2992770125735) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082F01LogValue.hi = N3.frac (2992770125737) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992770125735 : Int) * 1099511627776 = (2992770125735 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082F01LogPositive.lo = q11EdgeS001G036082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992770125737 : Int) * 1099511627776 = (2992770125737 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082F01LogPositive.hi = q11EdgeS001G036082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082F01AtanMagnitude : Rat := ((76387845327817936981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082F01AtanReduced : Rat := ((2627336321875000000 : Rat) / 76387845327817936981)
def q11EdgeS001G036082F01AtanRatio : Rat := ((2627336321875000000 : Rat) / 76387845327817936981)
def q11EdgeS001G036082F01AtanDown : Rat := ((37817362481 : Rat) / 1099511627776)
def q11EdgeS001G036082F01AtanUp : Rat := ((18908681241 : Rat) / 549755813888)
def q11EdgeS001G036082F01AtanIndex : Nat := 0
theorem q11EdgeS001G036082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082F01AtanArgument = q11EdgeS001G036082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082F01AtanArgument = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (76387845327817936981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76387845327817936981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082F01AtanMagnitude = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76387845327817936981 : Int) * 2627336321875000000 = (76387845327817936981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082F01AtanArgument = q11EdgeS001G036082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082F01AtanMagnitude = q11EdgeS001G036082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G036082F01AtanMagnitude = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (76387845327817936981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73760509005942936980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (76387845327817936981 : Int) = (2627336321875000000 : Int) * 1 * (76387845327817936981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082F01AtanMagnitude) = N3.frac (2627336321875000000) (76387845327817936981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082F01AtanReduced = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hInt14 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 76387845327817936981 = (2627336321875000000 : Int) * 76387845327817936981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082F01AtanMagnitude) = q11EdgeS001G036082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082F01AtanIndex_exact : atIdx q11EdgeS001G036082F01AtanReduced = q11EdgeS001G036082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G036082F01AtanReduced = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (76387845327817936981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76387845327817936980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 76387845327817936981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55369154752817936980 rfl
  have hBridge13 : q11EdgeS001G036082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082F01AtanIndex]
theorem q11EdgeS001G036082F01AtanRatio_exact : (q11EdgeS001G036082F01AtanReduced - (q11EdgeS001G036082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082F01AtanReduced * ((q11EdgeS001G036082F01AtanIndex : Rat) / 4)) = q11EdgeS001G036082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G036082F01AtanReduced = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 76387845327817936981) * (76387845327817936981 : Int) = (2627336321875000000 : Int) * 76387845327817936981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082F01AtanReduced - ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (76387845327817936981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 76387845327817936981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082F01AtanReduced * ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082F01AtanReduced * ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (76387845327817936981 : Int) = (2627336321875000000 : Int) * 76387845327817936981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F01AtanReduced - ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F01AtanReduced * ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (76387845327817936981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082F01AtanRatio = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hInt35 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76387845327817936981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 76387845327817936981 = (2627336321875000000 : Int) * 76387845327817936981 := rfl
  have hBridge38 : ((q11EdgeS001G036082F01AtanReduced - ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F01AtanReduced * ((q11EdgeS001G036082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082F01AtanDown_exact : rdn q11EdgeS001G036082F01AtanRatio = q11EdgeS001G036082F01AtanDown := by
  have hBridge1 : q11EdgeS001G036082F01AtanRatio = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hInt2 : 0 < (76387845327817936981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37817362481 : Int) * 76387845327817936981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75136730815908190139 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((37817362481 : Int)+1) * 76387845327817936981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251114511909746841 rfl
  have hBridge5 : (rdn q11EdgeS001G036082F01AtanRatio) = N3.frac (37817362481) 1099511627776 := root129_rdn_cert (37817362481 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37817362481 : Int) * 1099511627776 = (37817362481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082F01AtanRatio) = q11EdgeS001G036082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082F01AtanUp_exact : rup q11EdgeS001G036082F01AtanRatio = q11EdgeS001G036082F01AtanUp := by
  have hBridge1 : q11EdgeS001G036082F01AtanRatio = N3.frac (2627336321875000000) (76387845327817936981) := rfl
  have hInt2 : 0 < (76387845327817936981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37817362482 : Int)-1) * 76387845327817936981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75136730815908190138 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (37817362482 : Int) * 76387845327817936981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1251114511909746842 rfl
  have hBridge5 : (rup q11EdgeS001G036082F01AtanRatio) = N3.frac (37817362482) 1099511627776 := root129_rup_cert (37817362482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F01AtanUp = N3.frac (18908681241) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37817362482 : Int) * 549755813888 = (18908681241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082F01AtanRatio) = q11EdgeS001G036082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082F01AtanH0 : Rat := ((8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G036082F01AtanH1 : Rat := ((2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G036082F01AtanH2 : Rat := ((1223391332392428971253160857363941184057300861419474555231917327431696641893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G036082F01AtanH3 : Rat := ((144555661896499931985725993203481594506768780040575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G036082F01AtanH4 : Rat := ((13285312639615746803489687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F01AtanP1 : Rat := ((1430152905019346475361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082F01AtanP2 : Rat := ((2045337331735275860878464433518893780080321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082F01AtanP3 : Rat := ((2925145126725723531705061759353248587946890312526805082827470881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082F01AtanP4 : Rat := ((4183404800589977895216402111254489268885704101278590734582342518452030534613211463041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082F01AtanP5 : Rat := ((5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082F01AtanP6 : Rat := ((8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082F01AtanH6_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 6 0 = q11EdgeS001G036082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082F01AtanH5_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 5 1 = q11EdgeS001G036082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1430152905019346475361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH6)) = q11EdgeS001G036082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 5 0 q11EdgeS001G036082F01AtanH6 q11EdgeS001G036082F01AtanH5 q11EdgeS001G036082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b00be24b7e9dc64 : q11EdgeS001G036082F01AtanH4 = N3.frac (13285312639615746803489687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanH4_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 4 2 = q11EdgeS001G036082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH4 = N3.frac (13285312639615746803489687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b00be24b7e9dc64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1430152905019346475361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1430152905019346475361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH5) = N3.frac (-1430152905019346475361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1430152905019346475361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285312639615746803489687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH5)) = N3.frac (13285312639615746803489687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285312639615746803489687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285312639615746803489687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH5)) = q11EdgeS001G036082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 4 1 q11EdgeS001G036082F01AtanH5 q11EdgeS001G036082F01AtanH4 q11EdgeS001G036082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_880b124bf1a7ff81 : q11EdgeS001G036082F01AtanH3 = N3.frac (144555661896499931985725993203481594506768780040575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanH3_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 3 3 = q11EdgeS001G036082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH3 = N3.frac (144555661896499931985725993203481594506768780040575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880b124bf1a7ff81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH4 = N3.frac (13285312639615746803489687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b00be24b7e9dc64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1430152905019346475361 : Int) * (13285312639615746803489687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19000028465636702348400747918632062738363102007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH4) = N3.frac (-19000028465636702348400747918632062738363102007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19000028465636702348400747918632062738363102007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144555661896499931985725993203481594506768780040575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH4)) = N3.frac (144555661896499931985725993203481594506768780040575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144555661896499931985725993203481594506768780040575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144555661896499931985725993203481594506768780040575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH4)) = q11EdgeS001G036082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 3 2 q11EdgeS001G036082F01AtanH4 q11EdgeS001G036082F01AtanH3 q11EdgeS001G036082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48d9d6966c863e29 : q11EdgeS001G036082F01AtanH2 = N3.frac (1223391332392428971253160857363941184057300861419474555231917327431696641893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanH2_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 2 4 = q11EdgeS001G036082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH2 = N3.frac (1223391332392428971253160857363941184057300861419474555231917327431696641893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48d9d6966c863e29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH3 = N3.frac (144555661896499931985725993203481594506768780040575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_880b124bf1a7ff81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1430152905019346475361 : Int) * (144555661896499931985725993203481594506768780040575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-206736699798273829612862130180269482229095823065876549271154012817772575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH3) = N3.frac (-206736699798273829612862130180269482229095823065876549271154012817772575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-206736699798273829612862130180269482229095823065876549271154012817772575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223391332392428971253160857363941184057300861419474555231917327431696641893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH3)) = N3.frac (1223391332392428971253160857363941184057300861419474555231917327431696641893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223391332392428971253160857363941184057300861419474555231917327431696641893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223391332392428971253160857363941184057300861419474555231917327431696641893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH3)) = q11EdgeS001G036082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 2 3 q11EdgeS001G036082F01AtanH3 q11EdgeS001G036082F01AtanH2 q11EdgeS001G036082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f9dfc8513a9f38f : q11EdgeS001G036082F01AtanH1 = N3.frac (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanH1_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 1 5 = q11EdgeS001G036082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH1 = N3.frac (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f9dfc8513a9f38f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH2 = N3.frac (1223391332392428971253160857363941184057300861419474555231917327431696641893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48d9d6966c863e29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1430152905019346475361 : Int) * (1223391332392428971253160857363941184057300861419474555231917327431696641893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1749636667996521203512860578866622980449049636945281695866125454514637863697964937657809364898373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH2) = N3.frac (-1749636667996521203512860578866622980449049636945281695866125454514637863697964937657809364898373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1749636667996521203512860578866622980449049636945281695866125454514637863697964937657809364898373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH2)) = N3.frac (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH2)) = q11EdgeS001G036082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 1 4 q11EdgeS001G036082F01AtanH2 q11EdgeS001G036082F01AtanH1 q11EdgeS001G036082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eeab89774b568685 : q11EdgeS001G036082F01AtanH0 = N3.frac (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanH0_exact : hsum (-q11EdgeS001G036082F01AtanDown ^ 2) 0 6 = q11EdgeS001G036082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge8 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (-1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F01AtanH0 = N3.frac (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eeab89774b568685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F01AtanH1 = N3.frac (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f9dfc8513a9f38f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1430152905019346475361 : Int) * (2465315389820654623962737210046966069385674673684988667592966931580149145412941870338863401046846907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3525777966540911802908250637591649526184645710669686569330969363101438094564289368699695513470364222645412320293014558427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH1) = N3.frac (-3525777966540911802908250637591649526184645710669686569330969363101438094564289368699695513470364222645412320293014558427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3525777966540911802908250637591649526184645710669686569330969363101438094564289368699695513470364222645412320293014558427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH1)) = N3.frac (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F01AtanDown ^ 2)) * q11EdgeS001G036082F01AtanH1)) = q11EdgeS001G036082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F01AtanDown ^ 2) 0 5 q11EdgeS001G036082F01AtanH1 q11EdgeS001G036082F01AtanH0 q11EdgeS001G036082F01AtanH1_exact hBridge33
theorem q11EdgeS001G036082F01AtanP0_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_193c2b2fb8033aee : q11EdgeS001G036082F01AtanP1 = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP1_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP1 = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_193c2b2fb8033aee
  have hBridge2 : q11EdgeS001G036082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP0 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1430152905019346475361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1430152905019346475361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP0 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 0 q11EdgeS001G036082F01AtanP0 q11EdgeS001G036082F01AtanP1 q11EdgeS001G036082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_266621a980bd47b8 : q11EdgeS001G036082F01AtanP2 = N3.frac (2045337331735275860878464433518893780080321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP2_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP2 = N3.frac (2045337331735275860878464433518893780080321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_266621a980bd47b8
  have hBridge2 : q11EdgeS001G036082F01AtanP1 = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_193c2b2fb8033aee
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1430152905019346475361 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2045337331735275860878464433518893780080321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP1 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (2045337331735275860878464433518893780080321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2045337331735275860878464433518893780080321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2045337331735275860878464433518893780080321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP1 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 1 q11EdgeS001G036082F01AtanP1 q11EdgeS001G036082F01AtanP2 q11EdgeS001G036082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_171aeee2b9be84a0 : q11EdgeS001G036082F01AtanP3 = N3.frac (2925145126725723531705061759353248587946890312526805082827470881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP3_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP3 = N3.frac (2925145126725723531705061759353248587946890312526805082827470881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_171aeee2b9be84a0
  have hBridge2 : q11EdgeS001G036082F01AtanP2 = N3.frac (2045337331735275860878464433518893780080321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_266621a980bd47b8
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2045337331735275860878464433518893780080321 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2925145126725723531705061759353248587946890312526805082827470881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP2 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (2925145126725723531705061759353248587946890312526805082827470881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2925145126725723531705061759353248587946890312526805082827470881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2925145126725723531705061759353248587946890312526805082827470881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP2 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 2 q11EdgeS001G036082F01AtanP2 q11EdgeS001G036082F01AtanP3 q11EdgeS001G036082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b5f085a796962ae : q11EdgeS001G036082F01AtanP4 = N3.frac (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP4_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP4 = N3.frac (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b5f085a796962ae
  have hBridge2 : q11EdgeS001G036082F01AtanP3 = N3.frac (2925145126725723531705061759353248587946890312526805082827470881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_171aeee2b9be84a0
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2925145126725723531705061759353248587946890312526805082827470881 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP3 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP3 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 3 q11EdgeS001G036082F01AtanP3 q11EdgeS001G036082F01AtanP4 q11EdgeS001G036082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_589c1e34b7e40159 : q11EdgeS001G036082F01AtanP5 = N3.frac (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP5_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP5 = N3.frac (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_589c1e34b7e40159
  have hBridge2 : q11EdgeS001G036082F01AtanP4 = N3.frac (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b5f085a796962ae
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4183404800589977895216402111254489268885704101278590734582342518452030534613211463041 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP4 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP4 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 4 q11EdgeS001G036082F01AtanP4 q11EdgeS001G036082F01AtanP5 q11EdgeS001G036082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02b0579d57c41d93 : q11EdgeS001G036082F01AtanP6 = N3.frac (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanP6_exact : (q11EdgeS001G036082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G036082F01AtanP6 = N3.frac (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02b0579d57c41d93
  have hBridge2 : q11EdgeS001G036082F01AtanP5 = N3.frac (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_589c1e34b7e40159
  have hBridge3 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37817362481 : Int) * (37817362481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1430152905019346475361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F01AtanDown ^ 2) = (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanDown) := pow_two q11EdgeS001G036082F01AtanDown
  have hBridge10 : (q11EdgeS001G036082F01AtanDown ^ 2) = N3.frac (1430152905019346475361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5982908528435636738629226208672079785396669190855126931689544018712587752384682321845700437339805468632801 : Int) * (1430152905019346475361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F01AtanP5 * (q11EdgeS001G036082F01AtanDown ^ 2)) = N3.frac (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F01AtanP5 * (q11EdgeS001G036082F01AtanDown ^ 2)) = q11EdgeS001G036082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F01AtanDown ^ 2) 5 q11EdgeS001G036082F01AtanP5 q11EdgeS001G036082F01AtanP6 q11EdgeS001G036082F01AtanP5_exact hBridge19
def q11EdgeS001G036082F01AtanSeries : QI := ⟨((5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Rat) / (45045 * 2 ^ 520)), ((5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082F01AtanShifted : QI := ⟨((5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Rat) / (45045 * 2 ^ 520)), ((5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082F01AtanPositive : QI := ⟨((4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G036082F01AtanValue : QI := ⟨((1689306365701 : Rat) / 1099511627776), ((1689306365703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_110e46496b3966df : q11EdgeS001G036082F01AtanSeries.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e192c5cf9f15f61 : q11EdgeS001G036082F01AtanSeries.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanSeries_exact : atser q11EdgeS001G036082F01AtanRatio = q11EdgeS001G036082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082F01AtanRatio q11EdgeS001G036082F01AtanDown q11EdgeS001G036082F01AtanUp q11EdgeS001G036082F01AtanH0 q11EdgeS001G036082F01AtanP6 q11EdgeS001G036082F01AtanSeries
    q11EdgeS001G036082F01AtanDown_exact q11EdgeS001G036082F01AtanUp_exact q11EdgeS001G036082F01AtanH0_exact q11EdgeS001G036082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01AtanDown = N3.frac (37817362481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082F01AtanUp = N3.frac (18908681241) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082F01AtanH0 = N3.frac (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eeab89774b568685
  have hBridge7 : q11EdgeS001G036082F01AtanP6 = N3.frac (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02b0579d57c41d93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37817362481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37817362481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (37817362481 : Int) * (8943970049604597351354851680352844495026245926442589785388903701050242572193790450023021453602207221702759078565277049989413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (338237357385104608760238942453895466247832943808929080750440168817819483745630384825876717105714193684809170111916639619639988633413653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) = N3.frac (338237357385104608760238942453895466247832943808929080750440168817819483745630384825876717105714193684809170111916639619639988633413653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37817362481 : Int) * (8556474012407249179707810394272747819237392856722262043611884456191641027599722101981834067754693378654868199320342542902916161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) = N3.frac (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat)) = N3.frac (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((338237357385104608760238942453895466247832943808929080750440168817819483745630384825876717105714193684809170111916639619639988633413653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) - ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat))) = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((338237357385104608760238942453895466247832943808929080750440168817819483745630384825876717105714193684809170111916639619639988633413653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (323583279286461433621100175347032030660002750652065881245538464959288853542970016105514267417473953289601738888977151782044874452489955441 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5315750368513959860938381504341463615765983375050986218317670966585633500997472161093826628336135341389026464077312475073180567549671605554397023417605539275129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) + ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat))) = N3.frac (5315750368513959860938381504341463615765983375050986218317670966585633500997472161093826628336135341389026464077312475073180567549671605554397023417605539275129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18908681241 : Int) * 1099511627776 - (37817362481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082F01AtanUp - q11EdgeS001G036082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5315750368513959860938381504341463615765983375050986218317670966585633500997472161093826628336135341389026464077312475073180567549671605554397023417605539275129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) + ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F01AtanUp - q11EdgeS001G036082F01AtanDown)) = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082F01AtanSeries.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_110e46496b3966df
  have hBridge52 : q11EdgeS001G036082F01AtanSeries.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e192c5cf9f15f61
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) - ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat))) = q11EdgeS001G036082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanH0) + ((q11EdgeS001G036082F01AtanDown * q11EdgeS001G036082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F01AtanUp - q11EdgeS001G036082F01AtanDown)) = q11EdgeS001G036082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ff88bcc88564eb5 : q11EdgeS001G036082F01AtanShifted.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd89d50bcae4d816 : q11EdgeS001G036082F01AtanShifted.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanShifted_exact : atanS q11EdgeS001G036082F01AtanReduced = q11EdgeS001G036082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082F01AtanReduced q11EdgeS001G036082F01AtanRatio q11EdgeS001G036082F01AtanIndex q11EdgeS001G036082F01AtanSeries q11EdgeS001G036082F01AtanShifted
    q11EdgeS001G036082F01AtanIndex_exact q11EdgeS001G036082F01AtanRatio_exact q11EdgeS001G036082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01AtanSeries.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_110e46496b3966df
  have hBridge5 : q11EdgeS001G036082F01AtanSeries.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e192c5cf9f15f61
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082F01AtanSeries.lo) = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082F01AtanSeries.hi) = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082F01AtanShifted.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ff88bcc88564eb5
  have hBridge17 : q11EdgeS001G036082F01AtanShifted.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd89d50bcae4d816
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082F01AtanSeries.lo) = q11EdgeS001G036082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082F01AtanSeries.hi) = q11EdgeS001G036082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0be1cd7cda6ceda6 : q11EdgeS001G036082F01AtanPositive.lo = N3.frac (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d38bb7969214aa8c : q11EdgeS001G036082F01AtanPositive.hi = N3.frac (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F01AtanPositive_exact : atanP q11EdgeS001G036082F01AtanMagnitude = q11EdgeS001G036082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082F01AtanMagnitude q11EdgeS001G036082F01AtanReduced q11EdgeS001G036082F01AtanShifted q11EdgeS001G036082F01AtanPositive
    q11EdgeS001G036082F01AtanReduced_exact q11EdgeS001G036082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01AtanMagnitude = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (76387845327817936981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73760509005942936980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082F01AtanShifted.lo = N3.frac (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ff88bcc88564eb5
  have hBridge24 : q11EdgeS001G036082F01AtanShifted.hi = N3.frac (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd89d50bcae4d816
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5315750368654579024387365374404047662982016551293431821654014592076084226243797031068962970694454529801521459918206879185544328877997059618870564229227380253049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F01AtanShifted.hi) = N3.frac (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5315750368513959858695949378886285880771759159896054245843851904566816943965890598925954873283353129777812590874217978776240517049059943704826043461850148068999 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F01AtanShifted.lo) = N3.frac (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082F01AtanPositive.lo = N3.frac (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0be1cd7cda6ceda6
  have hBridge46 : q11EdgeS001G036082F01AtanPositive.hi = N3.frac (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d38bb7969214aa8c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F01AtanShifted.hi) = q11EdgeS001G036082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F01AtanShifted.lo) = q11EdgeS001G036082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082F01AtanValue_exact : atanI q11EdgeS001G036082F01AtanArgument = q11EdgeS001G036082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082F01AtanArgument q11EdgeS001G036082F01AtanMagnitude q11EdgeS001G036082F01AtanPositive q11EdgeS001G036082F01AtanValue
    q11EdgeS001G036082F01AtanMagnitude_exact q11EdgeS001G036082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01AtanArgument = N3.frac (76387845327817936981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (76387845327817936981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76387845327817936981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F01AtanPositive.lo = N3.frac (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0be1cd7cda6ceda6
  have hBridge10 : q11EdgeS001G036082F01AtanPositive.hi = N3.frac (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d38bb7969214aa8c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689306365701 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1038576931351936034040260010305502700718335616862691710537799459427454623205792183281478440698064471416618489152426174256296823590807674411036340430190557120112748749737951232 rfl
  have hInt13 : (4530884703711840844422263911150395066466338212427547576942126804688540989387893298526539858464414906786411570263996909791135039699955813543646276165642815712908543242083499307 : Int) * 1099511627776 < ((1689306365701 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1910420667301698176654622587566481375513637202417505358307697734090352313975179123212859585478342583760615324578092693715907002831380476190707330075078281279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G036082F01AtanPositive.lo) = N3.frac (1689306365701) 1099511627776 := root129_rdn_cert (1689306365701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689306365703 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1038576994591431951681891468387632279621498802859678181559438040588290767304575957513775336628563454016759872959085375689840199968315779530338900576681060025878453218101428223 rfl
  have hInt17 : (4530884703714522942171296466196843203153400603615862605504480262525581990949884807934356556141101574079833518059444773398192317240077087615144191827282893737494143003301249749 : Int) * 1099511627776 ≤ (1689306365703 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1910420604062202259012991129484351796610474016420518887286059152929516169876395348980562689547843601160473940771433492282363626453872371071404769928587778374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G036082F01AtanPositive.hi) = N3.frac (1689306365703) 1099511627776 := root129_rup_cert (1689306365703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082F01AtanValue.lo = N3.frac (1689306365701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082F01AtanValue.hi = N3.frac (1689306365703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689306365701 : Int) * 1099511627776 = (1689306365701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082F01AtanPositive.lo) = q11EdgeS001G036082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689306365703 : Int) * 1099511627776 = (1689306365703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082F01AtanPositive.hi) = q11EdgeS001G036082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082F01 : EV := ⟨⟨((1773320646215 : Rat) / 1099511627776), ((443330161555 : Rat) / 274877906944)⟩, ⟨((2992770125735 : Rat) / 2199023255552), ((2992770125737 : Rat) / 2199023255552)⟩, ⟨((1689306365701 : Rat) / 1099511627776), ((1689306365703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082F01AtU_exact : edge q11EdgeS001G036082F01U q11EdgeS001G036082Y = q11EdgeS001G036082F01 := by
  refine q11Edge082_exact q11EdgeS001G036082F01U q11EdgeS001G036082Y q11EdgeS001G036082F01LogArgument q11EdgeS001G036082F01AtanArgument q11EdgeS001G036082F01LogValue q11EdgeS001G036082F01AtanValue q11EdgeS001G036082F01
    q11EdgeS001G036082F01LogArgument_exact q11EdgeS001G036082F01AtanArgument_exact q11EdgeS001G036082F01LogValue_exact q11EdgeS001G036082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F01U = N3.frac (76387845327817936981) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (76387845327817936981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76387845327817936981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082F01LogValue.lo = N3.frac (2992770125735) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082F01LogValue.hi = N3.frac (2992770125737) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992770125735 : Int) * (2199023255552 : Int) = (2992770125735 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) = N3.frac (2992770125735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992770125737 : Int) * (2199023255552 : Int) = (2992770125737 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) = N3.frac (2992770125737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082F01AtanValue.lo = N3.frac (1689306365701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082F01AtanValue.hi = N3.frac (1689306365703) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992770125735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793746870183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) - (1 : Rat)) = N3.frac (793746870183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76387845327817936981 : Int) * (793746870183 : Int) * (43097877039446460548450877440000 : Int) = (60632613148978587103516681937523 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) - (1 : Rat))) = N3.frac (60632613148978587103516681937523) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1689306365701 : Int) * (538723462993080756855635968 : Int) = (110959399334522224900234375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.lo) = N3.frac (110959399334522224900234375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((60632613148978587103516681937523 : Int) * 538723462993080756855635968 + (110959399334522224900234375 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (69509365095740365095535431937523 : Int) * 43097877039446460548450877440000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.lo)) = N3.frac (69509365095740365095535431937523) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992770125737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793746870185 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) - (1 : Rat)) = N3.frac (793746870185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (76387845327817936981 : Int) * (793746870185 : Int) * (8619575407889292109690175488000 : Int) = (12126522629826272558834463562297 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) - (1 : Rat))) = N3.frac (12126522629826272558834463562297) (8619575407889292109690175488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1689306365703 : Int) * (538723462993080756855635968 : Int) = (110959399334653591716328125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.hi) = N3.frac (110959399334653591716328125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12126522629826272558834463562297 : Int) * 538723462993080756855635968 + (110959399334653591716328125 : Int) * 8619575407889292109690175488000) * (8619575407889292109690175488000 : Int) = (13901873019180730026295713562297 : Int) * 8619575407889292109690175488000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.hi)) = N3.frac (13901873019180730026295713562297) (8619575407889292109690175488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1773320646215 : Int) * 43097877039446460548450877440000 ≤ (69509365095740365095535431937523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7958444387283220824606373838848 rfl
  have hInt80 : (69509365095740365095535431937523 : Int) * 1099511627776 < ((1773320646215 : Int)+1) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35139432652163239723844503601151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.lo))) = N3.frac (1773320646215) 1099511627776 := root129_rdn_cert (1773320646215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8619575407889292109690175488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1773320646220 : Int)-1) * 8619575407889292109690175488000 < (13901873019180730026295713562297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3020146378159474156940371689471 rfl
  have hInt84 : (13901873019180730026295713562297 : Int) * 1099511627776 ≤ (1773320646220 : Int) * 8619575407889292109690175488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5599429029729817952749803798528 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.hi))) = N3.frac (1773320646220) 1099511627776 := root129_rup_cert (1773320646220 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082F01.g.lo = N3.frac (1773320646215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1773320646215 : Int) * 1099511627776 = (1773320646215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.lo))) = q11EdgeS001G036082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082F01.g.hi = N3.frac (443330161555) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1773320646220 : Int) * 274877906944 = (443330161555 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F01AtanValue.hi))) = q11EdgeS001G036082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082F01.l.lo = N3.frac (2992770125735) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992770125735 : Int) * 2199023255552 = (2992770125735 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.lo) = q11EdgeS001G036082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082F01.l.hi = N3.frac (2992770125737) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992770125737 : Int) * 2199023255552 = (2992770125737 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F01LogValue.hi) = q11EdgeS001G036082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082F01.a.lo = N3.frac (1689306365701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689306365701 : Int) * 1099511627776 = (1689306365701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082F01AtanValue.lo = q11EdgeS001G036082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082F01.a.hi = N3.frac (1689306365703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689306365703 : Int) * 1099511627776 = (1689306365703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082F01AtanValue.hi = q11EdgeS001G036082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082F01_exact : edge (q11EdgeS001G036082X + frequencyEdge 1) q11EdgeS001G036082Y = q11EdgeS001G036082F01 := by
  rw [q11EdgeS001G036082F01U_exact]
  exact q11EdgeS001G036082F01AtU_exact

end Li2Lean.P0.Q11Data
end
