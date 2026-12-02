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
def q11EdgeS001G036082E2U : Rat := ((7792586384001979481 : Rat) / 19598645412518845000)
def q11EdgeS001G036082E2LogArgument : Rat := ((67627298700376699612891602326345029361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082E2AtanArgument : Rat := ((7792586384001979481 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082E2U_exact : q11EdgeS001G036082X - 2 = q11EdgeS001G036082E2U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 1 - (2 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (7792586384001979481 : Int) * 19598645412518845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082X - (2 : Rat)) = N3.frac (7792586384001979481) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082E2U = N3.frac (7792586384001979481) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7792586384001979481 : Int) * 19598645412518845000 = (7792586384001979481 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - (2 : Rat)) = q11EdgeS001G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082E2LogArgument_exact : q11EdgeS001G036082E2U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082E2LogArgument := by
  have hBridge1 : q11EdgeS001G036082E2U = N3.frac (7792586384001979481) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7792586384001979481 : Int) * (7792586384001979481 : Int) * (384106902005645968101847480134025000000 : Int) = (60724402552133046009375977326345029361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082E2U * q11EdgeS001G036082E2U) = N3.frac (60724402552133046009375977326345029361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2U ^ 2) = (q11EdgeS001G036082E2U * q11EdgeS001G036082E2U) := pow_two q11EdgeS001G036082E2U
  have hBridge8 : (q11EdgeS001G036082E2U ^ 2) = N3.frac (60724402552133046009375977326345029361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60724402552133046009375977326345029361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082E2U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082E2LogArgument = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 = (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082E2U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082E2AtanArgument_exact : q11EdgeS001G036082E2U / q11EdgeS001G036082Y = q11EdgeS001G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G036082E2U = N3.frac (7792586384001979481) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7792586384001979481 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (7792586384001979481 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082E2U / q11EdgeS001G036082Y) = N3.frac (7792586384001979481) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082E2AtanArgument = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7792586384001979481 : Int) * 2627336321875000000 = (7792586384001979481 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082E2U / q11EdgeS001G036082Y) = q11EdgeS001G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082E2LogK : Int := -2
def q11EdgeS001G036082E2LogDown : Rat := ((96792066073 : Rat) / 137438953472)
def q11EdgeS001G036082E2LogUp : Rat := ((774336528585 : Rat) / 1099511627776)
def q11EdgeS001G036082E2LogY : Rat := ((-40646887399 : Rat) / 234231019545)
theorem q11EdgeS001G036082E2LogK_exact : logRed q11EdgeS001G036082E2LogArgument = q11EdgeS001G036082E2LogK := by
  have hBridge1 : q11EdgeS001G036082E2LogArgument = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-34624974051284630736069709171434315759 : Int) * 67627298700376699612891602326345029361 + (6096202516622830929702046712685926632 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082E2LogArgument.num = (67627298700376699612891602326345029361 : Int) ∧ q11EdgeS001G036082E2LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-34624974051284630736069709171434315759) (6096202516622830929702046712685926632) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 67627298700376699612891602326345029361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (67627298700376699612891602326345029361 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 67627298700376699612891602326345029361 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48013362750705746012730935016753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67627298700376699612891602326345029361 : Int) * 8 * (48013362750705746012730935016753125000 : Int) = (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G036082E2LogArgument / pow2z (-3 : Int)) = N3.frac (67627298700376699612891602326345029361) (48013362750705746012730935016753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (48013362750705746012730935016753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48013362750705746012730935016753124999 rfl
  have hInt42 : (4 : Int) * 48013362750705746012730935016753125000 < (67627298700376699612891602326345029361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10828445098307114787751066912022588082 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (125 : Int) - 128 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 67627298700376699612891602326345029361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G036082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G036082E2LogDown_exact : rdn (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK) = q11EdgeS001G036082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G036082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G036082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G036082E2LogArgument = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := rfl
  have hInt11 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67627298700376699612891602326345029361 : Int) * 4 * (96026725501411492025461870033506250000 : Int) = (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK) = N3.frac (67627298700376699612891602326345029361) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (96026725501411492025461870033506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (774336528584 : Int) * 96026725501411492025461870033506250000 ≤ (67627298700376699612891602326345029361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93312768632891367078286210451973131136 rfl
  have hInt19 : (67627298700376699612891602326345029361 : Int) * 1099511627776 < ((774336528584 : Int)+1) * 96026725501411492025461870033506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2713956868520124947175659581533118863 rfl
  have hBridge20 : (rdn (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK)) = N3.frac (774336528584) 1099511627776 := root129_rdn_cert (774336528584 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G036082E2LogDown = N3.frac (96792066073) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (774336528584 : Int) * 137438953472 = (96792066073 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK)) = q11EdgeS001G036082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G036082E2LogUp_exact : rup (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK) = q11EdgeS001G036082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G036082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G036082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G036082E2LogArgument = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := rfl
  have hInt18 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67627298700376699612891602326345029361 : Int) * 4 * (96026725501411492025461870033506250000 : Int) = (67627298700376699612891602326345029361 : Int) * 384106902005645968101847480134025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK) = N3.frac (67627298700376699612891602326345029361) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (96026725501411492025461870033506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((774336528585 : Int)-1) * 96026725501411492025461870033506250000 < (67627298700376699612891602326345029361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93312768632891367078286210451973131135 rfl
  have hInt26 : (67627298700376699612891602326345029361 : Int) * 1099511627776 ≤ (774336528585 : Int) * 96026725501411492025461870033506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2713956868520124947175659581533118864 rfl
  have hBridge27 : (rup (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK)) = N3.frac (774336528585) 1099511627776 := root129_rup_cert (774336528585 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G036082E2LogUp = N3.frac (774336528585) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (774336528585 : Int) * 1099511627776 = (774336528585 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G036082E2LogArgument / pow2z q11EdgeS001G036082E2LogK)) = q11EdgeS001G036082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G036082E2LogY_exact : logCoordinate q11EdgeS001G036082E2LogDown = q11EdgeS001G036082E2LogY := by
  have hBridge1 : q11EdgeS001G036082E2LogDown = N3.frac (96792066073) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((96792066073 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40646887399 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082E2LogDown - (1 : Rat)) = N3.frac (-40646887399) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((96792066073 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (234231019545 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082E2LogDown + (1 : Rat)) = N3.frac (234231019545) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-40646887399 : Int) * 137438953472 * (234231019545 : Int) = (-40646887399 : Int) * 137438953472 * (234231019545 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082E2LogDown - (1 : Rat)) / (q11EdgeS001G036082E2LogDown + (1 : Rat))) = N3.frac (-40646887399) (234231019545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082E2LogDown = ((q11EdgeS001G036082E2LogDown - (1 : Rat)) / (q11EdgeS001G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082E2LogDown = N3.frac (-40646887399) (234231019545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt23 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-40646887399 : Int) * 234231019545 = (-40646887399 : Int) * 234231019545 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082E2LogDown = q11EdgeS001G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082E2LogH0 : Rat := ((12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444 : Rat) / 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375)
def q11EdgeS001G036082E2LogH1 : Rat := ((78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269 : Rat) / 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375)
def q11EdgeS001G036082E2LogH2 : Rat := ((866418860612877606060681218019823536797485416841059296135041557821344 : Rat) / 4238731654300159712551976750887163556078419249003062325931492495609375)
def q11EdgeS001G036082E2LogH3 : Rat := ((11301824818133028013883508070429833167383600669 : Rat) / 77258648300894226115374234418703990193999999375)
def q11EdgeS001G036082E2LogH4 : Rat := ((22902792621667953960892 : Rat) / 201168625229330630692425)
def q11EdgeS001G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082E2LogP1 : Rat := ((1652169455226984985201 : Rat) / 54864170517090172007025)
def q11EdgeS001G036082E2LogP2 : Rat := ((2729663908785032343636960654416698189010401 : Rat) / 3010077206528346472027567574754700916649350625)
def q11EdgeS001G036082E2LogP3 : Rat := ((4509867333130129321283324382674821450496194723221264371820075601 : Rat) / 165145389128577651138388704580019359327730620091028402309019188140625)
def q11EdgeS001G036082E2LogP4 : Rat := ((7451065054923581374693205686910782757418134323174548314958084648249055876727686180801 : Rat) / 9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625)
def q11EdgeS001G036082E2LogP5 : Rat := ((12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001 : Rat) / 497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625)
def q11EdgeS001G036082E2LogP6 : Rat := ((20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201 : Rat) / 27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625)
theorem q11EdgeS001G036082E2LogH6_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 6 0 = q11EdgeS001G036082E2LogH6 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082E2LogH5_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 5 1 = q11EdgeS001G036082E2LogH5 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 54864170517090172007025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH6)) = q11EdgeS001G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 5 0 q11EdgeS001G036082E2LogH6 q11EdgeS001G036082E2LogH5 q11EdgeS001G036082E2LogH6_exact hBridge32
theorem q11EdgeS001G036082E2LogH4_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 4 2 = q11EdgeS001G036082E2LogH4 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH4 = N3.frac (22902792621667953960892) (201168625229330630692425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603505875687991892077275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (1 : Int) * (603505875687991892077275 : Int) = (1652169455226984985201 : Int) * 54864170517090172007025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH5) = N3.frac (1652169455226984985201) (603505875687991892077275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (603505875687991892077275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (201168625229330630692425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 603505875687991892077275 + (1652169455226984985201 : Int) * 9) * (201168625229330630692425 : Int) = (22902792621667953960892 : Int) * 9 * 603505875687991892077275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH5)) = N3.frac (22902792621667953960892) (201168625229330630692425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201168625229330630692425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201168625229330630692425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22902792621667953960892 : Int) * 201168625229330630692425 = (22902792621667953960892 : Int) * 201168625229330630692425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH5)) = q11EdgeS001G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 4 1 q11EdgeS001G036082E2LogH5 q11EdgeS001G036082E2LogH4 q11EdgeS001G036082E2LogH5_exact hBridge32
theorem q11EdgeS001G036082E2LogH3_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 3 3 = q11EdgeS001G036082E2LogH3 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH3 = N3.frac (11301824818133028013883508070429833167383600669) (77258648300894226115374234418703990193999999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH4 = N3.frac (22902792621667953960892) (201168625229330630692425) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201168625229330630692425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11036949757270603730767747774100570027714285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (22902792621667953960892 : Int) * (11036949757270603730767747774100570027714285625 : Int) = (37839294408917754730822899475609019952759292 : Int) * 54864170517090172007025 * 201168625229330630692425 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH4) = N3.frac (37839294408917754730822899475609019952759292) (11036949757270603730767747774100570027714285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11036949757270603730767747774100570027714285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77258648300894226115374234418703990193999999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11036949757270603730767747774100570027714285625 + (37839294408917754730822899475609019952759292 : Int) * 7) * (77258648300894226115374234418703990193999999375 : Int) = (11301824818133028013883508070429833167383600669 : Int) * 7 * 11036949757270603730767747774100570027714285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH4)) = N3.frac (11301824818133028013883508070429833167383600669) (77258648300894226115374234418703990193999999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77258648300894226115374234418703990193999999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77258648300894226115374234418703990193999999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11301824818133028013883508070429833167383600669 : Int) * 77258648300894226115374234418703990193999999375 = (11301824818133028013883508070429833167383600669 : Int) * 77258648300894226115374234418703990193999999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH4)) = q11EdgeS001G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 3 2 q11EdgeS001G036082E2LogH4 q11EdgeS001G036082E2LogH3 q11EdgeS001G036082E2LogH4_exact hBridge32
theorem q11EdgeS001G036082E2LogH2_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 2 4 = q11EdgeS001G036082E2LogH2 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH2 = N3.frac (866418860612877606060681218019823536797485416841059296135041557821344) (4238731654300159712551976750887163556078419249003062325931492495609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH3 = N3.frac (11301824818133028013883508070429833167383600669) (77258648300894226115374234418703990193999999375) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77258648300894226115374234418703990193999999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (11301824818133028013883508070429833167383600669 : Int) * (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) = (18672529752845663550285867842390825581801567040446830948743058699469 : Int) * 54864170517090172007025 * 77258648300894226115374234418703990193999999375 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH3) = N3.frac (18672529752845663550285867842390825581801567040446830948743058699469) (4238731654300159712551976750887163556078419249003062325931492495609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4238731654300159712551976750887163556078419249003062325931492495609375 + (18672529752845663550285867842390825581801567040446830948743058699469 : Int) * 5) * (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) = (866418860612877606060681218019823536797485416841059296135041557821344 : Int) * 5 * 4238731654300159712551976750887163556078419249003062325931492495609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH3)) = N3.frac (866418860612877606060681218019823536797485416841059296135041557821344) (4238731654300159712551976750887163556078419249003062325931492495609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (866418860612877606060681218019823536797485416841059296135041557821344 : Int) * 4238731654300159712551976750887163556078419249003062325931492495609375 = (866418860612877606060681218019823536797485416841059296135041557821344 : Int) * 4238731654300159712551976750887163556078419249003062325931492495609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH3)) = q11EdgeS001G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 2 3 q11EdgeS001G036082E2LogH3 q11EdgeS001G036082E2LogH2 q11EdgeS001G036082E2LogH3_exact hBridge32
theorem q11EdgeS001G036082E2LogH1_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 1 5 = q11EdgeS001G036082E2LogH1 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH1 = N3.frac (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269) (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH2 = N3.frac (866418860612877606060681218019823536797485416841059296135041557821344) (4238731654300159712551976750887163556078419249003062325931492495609375) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4238731654300159712551976750887163556078419249003062325931492495609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (866418860612877606060681218019823536797485416841059296135041557821344 : Int) * (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) = (1431470776937163032641061690106256066167082226537349465193796377490416788347117753641930144 : Int) * 54864170517090172007025 * 4238731654300159712551976750887163556078419249003062325931492495609375 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH2) = N3.frac (1431470776937163032641061690106256066167082226537349465193796377490416788347117753641930144) (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 + (1431470776937163032641061690106256066167082226537349465193796377490416788347117753641930144 : Int) * 3) * (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) = (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269 : Int) * 3 * 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH2)) = N3.frac (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269) (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269 : Int) * 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 = (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269 : Int) * 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH2)) = q11EdgeS001G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 1 4 q11EdgeS001G036082E2LogH2 q11EdgeS001G036082E2LogH1 q11EdgeS001G036082E2LogH2_exact hBridge32
theorem q11EdgeS001G036082E2LogH0_exact : hsum (q11EdgeS001G036082E2LogY ^ 2) 0 6 = q11EdgeS001G036082E2LogH0 := by
  have hBridge1 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt2 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge6 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge8 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E2LogH0 = N3.frac (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444) (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E2LogH1 = N3.frac (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269) (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375) := rfl
  have hInt19 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1652169455226984985201 : Int) * (78949636196174387602739062209823533131304788722630723100879141210730093856607017201693883269 : Int) * (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) = (130438177424602093054189130221238206282483689247389698609862167131840960016976423335745493012976586920946186502069 : Int) * 54864170517090172007025 * 232554496257711673710294001559151831195413119488280120907056034499719031204779698344155859375 := rfl
  have hBridge23 : ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH1) = N3.frac (130438177424602093054189130221238206282483689247389698609862167131840960016976423335745493012976586920946186502069) (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 + (130438177424602093054189130221238206282483689247389698609862167131840960016976423335745493012976586920946186502069 : Int) * 1) * (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) = (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444 : Int) * 1 * 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH1)) = N3.frac (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444) (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444 : Int) * 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 = (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444 : Int) * 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082E2LogY ^ 2) * q11EdgeS001G036082E2LogH1)) = q11EdgeS001G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 0 5 q11EdgeS001G036082E2LogH1 q11EdgeS001G036082E2LogH0 q11EdgeS001G036082E2LogH1_exact hBridge32
theorem q11EdgeS001G036082E2LogP0_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082E2LogP0 := by
  have hBridge1 : q11EdgeS001G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082E2LogP1_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082E2LogP1 := by
  have hBridge1 : q11EdgeS001G036082E2LogP1 = N3.frac (1652169455226984985201) (54864170517090172007025) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1652169455226984985201 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 1 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP0 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1652169455226984985201 : Int) * 54864170517090172007025 = (1652169455226984985201 : Int) * 54864170517090172007025 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP0 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 0 q11EdgeS001G036082E2LogP0 q11EdgeS001G036082E2LogP1 q11EdgeS001G036082E2LogP0_exact hBridge19
theorem q11EdgeS001G036082E2LogP2_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082E2LogP2 := by
  have hBridge1 : q11EdgeS001G036082E2LogP2 = N3.frac (2729663908785032343636960654416698189010401) (3010077206528346472027567574754700916649350625) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP1 = N3.frac (1652169455226984985201) (54864170517090172007025) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3010077206528346472027567574754700916649350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1652169455226984985201 : Int) * (1652169455226984985201 : Int) * (3010077206528346472027567574754700916649350625 : Int) = (2729663908785032343636960654416698189010401 : Int) * 54864170517090172007025 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP1 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (2729663908785032343636960654416698189010401) (3010077206528346472027567574754700916649350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3010077206528346472027567574754700916649350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3010077206528346472027567574754700916649350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2729663908785032343636960654416698189010401 : Int) * 3010077206528346472027567574754700916649350625 = (2729663908785032343636960654416698189010401 : Int) * 3010077206528346472027567574754700916649350625 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP1 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 1 q11EdgeS001G036082E2LogP1 q11EdgeS001G036082E2LogP2 q11EdgeS001G036082E2LogP1_exact hBridge19
theorem q11EdgeS001G036082E2LogP3_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082E2LogP3 := by
  have hBridge1 : q11EdgeS001G036082E2LogP3 = N3.frac (4509867333130129321283324382674821450496194723221264371820075601) (165145389128577651138388704580019359327730620091028402309019188140625) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP2 = N3.frac (2729663908785032343636960654416698189010401) (3010077206528346472027567574754700916649350625) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (3010077206528346472027567574754700916649350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165145389128577651138388704580019359327730620091028402309019188140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2729663908785032343636960654416698189010401 : Int) * (1652169455226984985201 : Int) * (165145389128577651138388704580019359327730620091028402309019188140625 : Int) = (4509867333130129321283324382674821450496194723221264371820075601 : Int) * 3010077206528346472027567574754700916649350625 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP2 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (4509867333130129321283324382674821450496194723221264371820075601) (165145389128577651138388704580019359327730620091028402309019188140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165145389128577651138388704580019359327730620091028402309019188140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165145389128577651138388704580019359327730620091028402309019188140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4509867333130129321283324382674821450496194723221264371820075601 : Int) * 165145389128577651138388704580019359327730620091028402309019188140625 = (4509867333130129321283324382674821450496194723221264371820075601 : Int) * 165145389128577651138388704580019359327730620091028402309019188140625 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP2 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 2 q11EdgeS001G036082E2LogP2 q11EdgeS001G036082E2LogP3 q11EdgeS001G036082E2LogP2_exact hBridge19
theorem q11EdgeS001G036082E2LogP4_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082E2LogP4 := by
  have hBridge1 : q11EdgeS001G036082E2LogP4 = N3.frac (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801) (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP3 = N3.frac (4509867333130129321283324382674821450496194723221264371820075601) (165145389128577651138388704580019359327730620091028402309019188140625) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (165145389128577651138388704580019359327730620091028402309019188140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4509867333130129321283324382674821450496194723221264371820075601 : Int) * (1652169455226984985201 : Int) * (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 : Int) = (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801 : Int) * 165145389128577651138388704580019359327730620091028402309019188140625 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP3 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801) (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801 : Int) * 9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 = (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801 : Int) * 9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP3 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 3 q11EdgeS001G036082E2LogP3 q11EdgeS001G036082E2LogP4 q11EdgeS001G036082E2LogP3_exact hBridge19
theorem q11EdgeS001G036082E2LogP5_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082E2LogP5 := by
  have hBridge1 : q11EdgeS001G036082E2LogP5 = N3.frac (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001) (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP4 = N3.frac (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801) (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7451065054923581374693205686910782757418134323174548314958084648249055876727686180801 : Int) * (1652169455226984985201 : Int) * (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 : Int) = (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001 : Int) * 9060564789261493780920545515291629786834277382660264450924261084404637579407001234187890625 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP4 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001) (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001 : Int) * 497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 = (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001 : Int) * 497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP4 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 4 q11EdgeS001G036082E2LogP4 q11EdgeS001G036082E2LogP5 q11EdgeS001G036082E2LogP4_exact hBridge19
theorem q11EdgeS001G036082E2LogP6_exact : (q11EdgeS001G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082E2LogP6 := by
  have hBridge1 : q11EdgeS001G036082E2LogP6 = N3.frac (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201) (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625) := rfl
  have hBridge2 : q11EdgeS001G036082E2LogP5 = N3.frac (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001) (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625) := rfl
  have hBridge3 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hInt4 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge8 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge10 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge9.trans hBridge8
  have hInt11 : (497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12310422092653918397698541802466945110705609255435968551710272061752129682935845699486275561511087195326001 : Int) * (1652169455226984985201 : Int) * (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 : Int) = (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201 : Int) * 497100371579185774610387605441394768848883865028811327628482078366260465820417712553866748377169077268607431640625 * 54864170517090172007025 := rfl
  have hBridge15 : (q11EdgeS001G036082E2LogP5 * (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201) (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201 : Int) * 27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 = (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201 : Int) * 27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 := rfl
  have hBridge19 : (q11EdgeS001G036082E2LogP5 * (q11EdgeS001G036082E2LogY ^ 2)) = q11EdgeS001G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2LogY ^ 2) 5 q11EdgeS001G036082E2LogP5 q11EdgeS001G036082E2LogP6 q11EdgeS001G036082E2LogP5_exact hBridge19
def q11EdgeS001G036082E2LogPositive : QI := ⟨((-477437958925 : Rat) / 274877906944), ((-1909751835111 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082E2LogPositive_exact : logPos q11EdgeS001G036082E2LogArgument q11EdgeS001G036082E2LogK = q11EdgeS001G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082E2LogArgument q11EdgeS001G036082E2LogK q11EdgeS001G036082E2LogDown q11EdgeS001G036082E2LogUp q11EdgeS001G036082E2LogY q11EdgeS001G036082E2LogH0 q11EdgeS001G036082E2LogP6 q11EdgeS001G036082E2LogPositive
    q11EdgeS001G036082E2LogDown_exact q11EdgeS001G036082E2LogUp_exact q11EdgeS001G036082E2LogY_exact q11EdgeS001G036082E2LogH0_exact q11EdgeS001G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2LogDown = N3.frac (96792066073) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G036082E2LogUp = N3.frac (774336528585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082E2LogY = N3.frac (-40646887399) (234231019545) := rfl
  have hBridge7 : q11EdgeS001G036082E2LogH0 = N3.frac (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444) (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375) := rfl
  have hBridge8 : q11EdgeS001G036082E2LogP6 = N3.frac (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201) (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (96792066073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96792066072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (234231019545 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234231019544 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-40646887399 : Int) * 1 < (0 : Int) * 234231019545 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40646887398 rfl
  have hBridge16 : q11EdgeS001G036082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082E2LogY) = N3.frac (40646887399) (234231019545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40646887399) (234231019545))
  have hInt18 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-40646887399 : Int) * (12889347714623703641387471003217037273403836224986880441074235511865859582741031045551658701360316236815203598611444 : Int) * (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) = (-523911865202867667567822809997140480810431708491678959540619905450818722852019812685701511071871342204858999044018957020794156 : Int) * 234231019545 * 12758909537199101548333281872995799067121352535739490742464373344734018622724054622215913208347339649894257412109375 := rfl
  have hBridge22 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0) = N3.frac (-523911865202867667567822809997140480810431708491678959540619905450818722852019812685701511071871342204858999044018957020794156) (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-523911865202867667567822809997140480810431708491678959540619905450818722852019812685701511071871342204858999044018957020794156 : Int) * (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) = (-1047823730405735335135645619994280961620863416983357919081239810901637445704039625371403022143742684409717998088037914041588312 : Int) * 1 * 2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) = N3.frac (-1047823730405735335135645619994280961620863416983357919081239810901637445704039625371403022143742684409717998088037914041588312) (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6388182490747389415166698117811192893452410210879880424781569141745686463237721440754573759354951345485347931261112383304697702312296673619384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40646887399 : Int) * (20338903362434264839259186182392795502561640510241791972989121460679799950521929903495759432771903659591439711727947933355511201 : Int) * (6388182490747389415166698117811192893452410210879880424781569141745686463237721440754573759354951345485347931261112383304697702312296673619384765625 : Int) = (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 234231019545 * 27272999550429333444443203274411947586232798553393157603870981100227386038967776720969375309026178988130006738049748701590990644775390625 := rfl
  have hBridge32 : ((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) = N3.frac (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199) (6388182490747389415166698117811192893452410210879880424781569141745686463237721440754573759354951345485347931261112383304697702312296673619384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (234231019545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-40646887399 : Int) * (-40646887399 : Int) * (54864170517090172007025 : Int) = (1652169455226984985201 : Int) * 234231019545 * 234231019545 := rfl
  have hBridge37 : (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) = N3.frac (1652169455226984985201) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082E2LogY ^ 2) = (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogY) := pow_two q11EdgeS001G036082E2LogY
  have hBridge39 : (q11EdgeS001G036082E2LogY ^ 2) = N3.frac (1652169455226984985201) (54864170517090172007025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 54864170517090172007025 - (1652169455226984985201 : Int) * 1) * (54864170517090172007025 : Int) = (53212001061863187021824 : Int) * 1 * 54864170517090172007025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2)) = N3.frac (53212001061863187021824) (54864170517090172007025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6388182490747389415166698117811192893452410210879880424781569141745686463237721440754573759354951345485347931261112383304697702312296673619384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (54864170517090172007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6195809948045025974227767623188251778337083272836419068297383989744762161265057778430951375600752054167718847417249683316231931920855859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53212001061863187021824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 54864170517090172007025 * (6195809948045025974227767623188251778337083272836419068297383989744762161265057778430951375600752054167718847417249683316231931920855859200000000000 : Int) = (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 6388182490747389415166698117811192893452410210879880424781569141745686463237721440754573759354951345485347931261112383304697702312296673619384765625 * (53212001061863187021824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))) = N3.frac (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199) (6195809948045025974227767623188251778337083272836419068297383989744762161265057778430951375600752054167718847417249683316231931920855859200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6195809948045025974227767623188251778337083272836419068297383989744762161265057778430951375600752054167718847417249683316231931920855859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * (3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 : Int) = (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 1 * 6195809948045025974227767623188251778337083272836419068297383989744762161265057778430951375600752054167718847417249683316231931920855859200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2)))) = N3.frac (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199) (3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G036082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G036082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G036082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G036082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((774336528585 : Int) * 137438953472 - (96792066073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (774336528584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (96792066073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (774336528584 : Int) = (1 : Int) * 1099511627776 * (96792066073 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) / q11EdgeS001G036082E2LogDown) = N3.frac (1) (774336528584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1047823730405735335135645619994280961620863416983357919081239810901637445704039625371403022143742684409717998088037914041588312 : Int) * 3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 - (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375) * (47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000 : Int) = (-16727039249230012305487505722443034370160633532422934799165237962857937140385192750237166683597031758693701642364479169395063607109024275850396141791 : Int) * 2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 * 3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) = N3.frac (-16727039249230012305487505722443034370160633532422934799165237962857937140385192750237166683597031758693701642364479169395063607109024275850396141791) (47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16727039249230012305487505722443034370160633532422934799165237962857937140385192750237166683597031758693701642364479169395063607109024275850396141791 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000) * (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Int) = (-4046094017555134056759411189438772425092383936084996442658894945203542896122774127009590337414758007772169812867318985253403975202795796729237216785384888963 : Int) * 47707736599946700001553810698549538693195541200840426825889856721034668641740944893918325592125790817091435125112822561534985875790590115840000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogK : Rat) * L2.hi)) = N3.frac (-4046094017555134056759411189438772425092383936084996442658894945203542896122774127009590337414758007772169812867318985253403975202795796729237216785384888963) (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1047823730405735335135645619994280961620863416983357919081239810901637445704039625371403022143742684409717998088037914041588312 : Int) * 3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 + (826713114792008049460712975332096635181456617876515024590070869464186234582710656067563070137871678502289276306902919368436220023130256199 : Int) * 2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375) * (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) = (-83635196118836241849468288995265373649660285844170354842842876027418771804441283625448392383580445992236269722469847295712268452805943495689921254309 : Int) * 2988532389180569659324092708567673218993794292685631967126519194376570938845672019357903157914429370683135265079052135302734375 * 3097904974022512987113883811594125889168541636418209534148691994872381080632528889215475687800376027083859423708624841658115965960427929600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) = N3.frac (-83635196118836241849468288995265373649660285844170354842842876027418771804441283625448392383580445992236269722469847295712268452805943495689921254309) (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (774336528584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-83635196118836241849468288995265373649660285844170354842842876027418771804441283625448392383580445992236269722469847295712268452805943495689921254309 : Int) * 774336528584 + (1 : Int) * 238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000) * (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) = (-83635196118528186276478674013054649498104200672688913422506006236029158675621356282465204128037618640659207377343785044298056778186642426889921254309 : Int) * 238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 * 774336528584 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) / q11EdgeS001G036082E2LogDown)) = N3.frac (-83635196118528186276478674013054649498104200672688913422506006236029158675621356282465204128037618640659207377343785044298056778186642426889921254309) (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-83635196118528186276478674013054649498104200672688913422506006236029158675621356282465204128037618640659207377343785044298056778186642426889921254309 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000) * (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Int) = (-4046094016308826681257107166341506904069781347252855271172057650376697863949302388377451900145569046817594772922007767374027260274967601631801578959174870397 : Int) * 238538682999733500007769053492747693465977706004202134129449283605173343208704724469591627960628954085457175625564112807674929378952950579200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) / q11EdgeS001G036082E2LogDown)) + ((q11EdgeS001G036082E2LogK : Rat) * L2.lo)) = N3.frac (-4046094016308826681257107166341506904069781347252855271172057650376697863949302388377451900145569046817594772922007767374027260274967601631801578959174870397) (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1909751835700 : Int) * 2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 ≤ (-4046094017555134056759411189438772425092383936084996442658894945203542896122774127009590337414758007772169812867318985253403975202795796729237216785384888963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186164780304823678671759843120023918893506949282867756586201344248510145280229766125538550314692365444092244781308410365423290685436641461670689618853363712 rfl
  have hInt115 : (-4046094017555134056759411189438772425092383936084996442658894945203542896122774127009590337414758007772169812867318985253403975202795796729237216785384888963 : Int) * 1099511627776 < ((-1909751835700 : Int)+1) * 2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143314545864448782341609819895090275110181585914418709521701815958260784492277308772817191488324764296700485937091128772027191530900766538329310381146636287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogK : Rat) * L2.hi))) = N3.frac (-1909751835700) 1099511627776 := root129_rdn_cert (-1909751835700 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1909751835111 : Int)-1) * 2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 < (-4046094016308826681257107166341506904069781347252855271172057650376697863949302388377451900145569046817594772922007767374027260274967601631801578959174870397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781772140545378676918312184275398379503826542198457878267948530220205987601426555515181120635529042467325771828866048152436899528601807150646399960694652927 rfl
  have hInt119 : (-4046094016308826681257107166341506904069781347252855271172057650376697863949302388377451900145569046817594772922007767374027260274967601631801578959174870397 : Int) * 1099511627776 ≤ (-1909751835111 : Int) * 2329479326169272461013369663015114194003688535197286466107903160206770929772507074898355741803017129740792730718399539137450482216337408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1547707185623893784095057478739715814499861992998828587839954629986564942171080519383174621167488087273466958889533490985013582687735600849353600039305347072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) / q11EdgeS001G036082E2LogDown)) + ((q11EdgeS001G036082E2LogK : Rat) * L2.lo))) = N3.frac (-1909751835111) 1099511627776 := root129_rup_cert (-1909751835111 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082E2LogPositive.lo = N3.frac (-477437958925) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G036082E2LogPositive.hi = N3.frac (-1909751835111) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1909751835700 : Int) * 274877906944 = (-477437958925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogK : Rat) * L2.hi))) = q11EdgeS001G036082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1909751835111 : Int) * 1099511627776 = (-1909751835111 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082E2LogY * q11EdgeS001G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E2LogY) * q11EdgeS001G036082E2LogP6) / ((1 : Rat) - (q11EdgeS001G036082E2LogY ^ 2))))) + ((q11EdgeS001G036082E2LogUp - q11EdgeS001G036082E2LogDown) / q11EdgeS001G036082E2LogDown)) + ((q11EdgeS001G036082E2LogK : Rat) * L2.lo))) = q11EdgeS001G036082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082E2LogValue : QI := ⟨((-477437958925 : Rat) / 274877906944), ((-1909751835111 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082E2LogValue_exact : logI q11EdgeS001G036082E2LogArgument = q11EdgeS001G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082E2LogArgument q11EdgeS001G036082E2LogK q11EdgeS001G036082E2LogPositive q11EdgeS001G036082E2LogValue q11EdgeS001G036082E2LogK_exact q11EdgeS001G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2LogArgument = N3.frac (67627298700376699612891602326345029361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (67627298700376699612891602326345029361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67627298700376699612891602326345029360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082E2LogPositive.lo = N3.frac (-477437958925) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G036082E2LogPositive.hi = N3.frac (-1909751835111) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082E2LogValue.lo = N3.frac (-477437958925) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G036082E2LogValue.hi = N3.frac (-1909751835111) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-477437958925 : Int) * 274877906944 = (-477437958925 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G036082E2LogPositive.lo = q11EdgeS001G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1909751835111 : Int) * 1099511627776 = (-1909751835111 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082E2LogPositive.hi = q11EdgeS001G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082E2AtanMagnitude : Rat := ((7792586384001979481 : Rat) / 2627336321875000000)
def q11EdgeS001G036082E2AtanReduced : Rat := ((2627336321875000000 : Rat) / 7792586384001979481)
def q11EdgeS001G036082E2AtanRatio : Rat := ((2716758903498020519 : Rat) / 33797681857882917924)
def q11EdgeS001G036082E2AtanDown : Rat := ((44191019029 : Rat) / 549755813888)
def q11EdgeS001G036082E2AtanUp : Rat := ((88382038059 : Rat) / 1099511627776)
def q11EdgeS001G036082E2AtanIndex : Nat := 1
theorem q11EdgeS001G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082E2AtanArgument = q11EdgeS001G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082E2AtanArgument = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (7792586384001979481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7792586384001979481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082E2AtanMagnitude = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7792586384001979481 : Int) * 2627336321875000000 = (7792586384001979481 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082E2AtanArgument = q11EdgeS001G036082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082E2AtanMagnitude = q11EdgeS001G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G036082E2AtanMagnitude = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (7792586384001979481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165250062126979480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (7792586384001979481 : Int) = (2627336321875000000 : Int) * 1 * (7792586384001979481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082E2AtanMagnitude) = N3.frac (2627336321875000000) (7792586384001979481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082E2AtanReduced = N3.frac (2627336321875000000) (7792586384001979481) := rfl
  have hInt14 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 7792586384001979481 = (2627336321875000000 : Int) * 7792586384001979481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082E2AtanMagnitude) = q11EdgeS001G036082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082E2AtanIndex_exact : atIdx q11EdgeS001G036082E2AtanReduced = q11EdgeS001G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G036082E2AtanReduced = N3.frac (2627336321875000000) (7792586384001979481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7792586384001979481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7792586384001979480 rfl
  have hInt12 : (1 : Int) * 7792586384001979481 ≤ (2627336321875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13226104190998020519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G036082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7792586384001979481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7792586384001979480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2627336321875000000 : Int) * 8 < (3 : Int) * 7792586384001979481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2359068577005938442 rfl
  have hBridge25 : q11EdgeS001G036082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G036082E2AtanIndex]
theorem q11EdgeS001G036082E2AtanRatio_exact : (q11EdgeS001G036082E2AtanReduced - (q11EdgeS001G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082E2AtanReduced * ((q11EdgeS001G036082E2AtanIndex : Rat) / 4)) = q11EdgeS001G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G036082E2AtanReduced = N3.frac (2627336321875000000) (7792586384001979481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G036082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G036082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G036082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31170345536007917924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 4 - (1 : Int) * 7792586384001979481) * (31170345536007917924 : Int) = (2716758903498020519 : Int) * 7792586384001979481 * 4 := rfl
  have hBridge16 : (q11EdgeS001G036082E2AtanReduced - ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2716758903498020519) (31170345536007917924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (1 : Int) * (7792586384001979481 : Int) = (656834080468750000 : Int) * 7792586384001979481 * 4 := rfl
  have hBridge22 : (q11EdgeS001G036082E2AtanReduced * ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (656834080468750000) (7792586384001979481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7792586384001979481 + (656834080468750000 : Int) * 1) * (7792586384001979481 : Int) = (8449420464470729481 : Int) * 1 * 7792586384001979481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082E2AtanReduced * ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8449420464470729481) (7792586384001979481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31170345536007917924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7792586384001979481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33797681857882917924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8449420464470729481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2716758903498020519 : Int) * 7792586384001979481 * (33797681857882917924 : Int) = (2716758903498020519 : Int) * 31170345536007917924 * (8449420464470729481 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082E2AtanReduced - ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082E2AtanReduced * ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2716758903498020519) (33797681857882917924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082E2AtanRatio = N3.frac (2716758903498020519) (33797681857882917924) := rfl
  have hInt35 : (33797681857882917924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33797681857882917924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2716758903498020519 : Int) * 33797681857882917924 = (2716758903498020519 : Int) * 33797681857882917924 := rfl
  have hBridge38 : ((q11EdgeS001G036082E2AtanReduced - ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082E2AtanReduced * ((q11EdgeS001G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082E2AtanDown_exact : rdn q11EdgeS001G036082E2AtanRatio = q11EdgeS001G036082E2AtanDown := by
  have hBridge1 : q11EdgeS001G036082E2AtanRatio = N3.frac (2716758903498020519) (33797681857882917924) := rfl
  have hInt2 : 0 < (33797681857882917924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88382038058 : Int) * 33797681857882917924 ≤ (2716758903498020519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24465241972479984152 rfl
  have hInt4 : (2716758903498020519 : Int) * 1099511627776 < ((88382038058 : Int)+1) * 33797681857882917924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9332439885402933771 rfl
  have hBridge5 : (rdn q11EdgeS001G036082E2AtanRatio) = N3.frac (88382038058) 1099511627776 := root129_rdn_cert (88382038058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88382038058 : Int) * 549755813888 = (44191019029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082E2AtanRatio) = q11EdgeS001G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082E2AtanUp_exact : rup q11EdgeS001G036082E2AtanRatio = q11EdgeS001G036082E2AtanUp := by
  have hBridge1 : q11EdgeS001G036082E2AtanRatio = N3.frac (2716758903498020519) (33797681857882917924) := rfl
  have hInt2 : 0 < (33797681857882917924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88382038059 : Int)-1) * 33797681857882917924 < (2716758903498020519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24465241972479984151 rfl
  have hInt4 : (2716758903498020519 : Int) * 1099511627776 ≤ (88382038059 : Int) * 33797681857882917924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9332439885402933772 rfl
  have hBridge5 : (rup q11EdgeS001G036082E2AtanRatio) = N3.frac (88382038059) 1099511627776 := root129_rup_cert (88382038059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082E2AtanUp = N3.frac (88382038059) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88382038059 : Int) * 1099511627776 = (88382038059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082E2AtanRatio) = q11EdgeS001G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082E2AtanH0 : Rat := ((8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G036082E2AtanH1 : Rat := ((9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G036082E2AtanH2 : Rat := ((19043783932119206953088463763591172373598306172585405703046576481559587917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G036082E2AtanH3 : Rat := ((8997835349949081314745845683696070449117519164559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G036082E2AtanH4 : Rat := ((3306970388474837269516415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082E2AtanP1 : Rat := ((1952846162821440102841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G036082E2AtanP2 : Rat := ((3813608135646422548966628135039432656271281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G036082E2AtanP3 : Rat := ((7447390014201742322920408436229862154980631928431296868234809321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G036082E2AtanP4 : Rat := ((14543607012268582808190999910425030596457358204674260941468739748562478996778265380961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G036082E2AtanP5 : Rat := ((28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G036082E2AtanP6 : Rat := ((55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G036082E2AtanH6_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 6 0 = q11EdgeS001G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082E2AtanH5_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 5 1 = q11EdgeS001G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1952846162821440102841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH6)) = q11EdgeS001G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 5 0 q11EdgeS001G036082E2AtanH6 q11EdgeS001G036082E2AtanH5 q11EdgeS001G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59faa94d954789f3 : q11EdgeS001G036082E2AtanH4 = N3.frac (3306970388474837269516415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanH4_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 4 2 = q11EdgeS001G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH4 = N3.frac (3306970388474837269516415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_59faa94d954789f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1952846162821440102841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1952846162821440102841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH5) = N3.frac (-1952846162821440102841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1952846162821440102841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306970388474837269516415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH5)) = N3.frac (3306970388474837269516415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306970388474837269516415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306970388474837269516415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH5)) = q11EdgeS001G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 4 1 q11EdgeS001G036082E2AtanH5 q11EdgeS001G036082E2AtanH4 q11EdgeS001G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b046d18317102f0b : q11EdgeS001G036082E2AtanH3 = N3.frac (8997835349949081314745845683696070449117519164559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanH3_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 3 3 = q11EdgeS001G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH3 = N3.frac (8997835349949081314745845683696070449117519164559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b046d18317102f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH4 = N3.frac (3306970388474837269516415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_59faa94d954789f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1952846162821440102841 : Int) * (3306970388474837269516415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6458004433697213091350602676561533571937635015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH4) = N3.frac (-6458004433697213091350602676561533571937635015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6458004433697213091350602676561533571937635015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997835349949081314745845683696070449117519164559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH4)) = N3.frac (8997835349949081314745845683696070449117519164559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997835349949081314745845683696070449117519164559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997835349949081314745845683696070449117519164559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH4)) = q11EdgeS001G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 3 2 q11EdgeS001G036082E2AtanH4 q11EdgeS001G036082E2AtanH3 q11EdgeS001G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_789190a6683eae8f : q11EdgeS001G036082E2AtanH2 = N3.frac (19043783932119206953088463763591172373598306172585405703046576481559587917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanH2_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 2 4 = q11EdgeS001G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH2 = N3.frac (19043783932119206953088463763591172373598306172585405703046576481559587917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_789190a6683eae8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH3 = N3.frac (8997835349949081314745845683696070449117519164559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b046d18317102f0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1952846162821440102841 : Int) * (8997835349949081314745845683696070449117519164559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17571388236847173136135897328148436119233579654181165572788133362412119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH3) = N3.frac (-17571388236847173136135897328148436119233579654181165572788133362412119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17571388236847173136135897328148436119233579654181165572788133362412119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19043783932119206953088463763591172373598306172585405703046576481559587917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH3)) = N3.frac (19043783932119206953088463763591172373598306172585405703046576481559587917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19043783932119206953088463763591172373598306172585405703046576481559587917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19043783932119206953088463763591172373598306172585405703046576481559587917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH3)) = q11EdgeS001G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 2 3 q11EdgeS001G036082E2AtanH3 q11EdgeS001G036082E2AtanH2 q11EdgeS001G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9cc2ca43745c3dc : q11EdgeS001G036082E2AtanH1 = N3.frac (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanH1_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 1 5 = q11EdgeS001G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH1 = N3.frac (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9cc2ca43745c3dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH2 = N3.frac (19043783932119206953088463763591172373598306172585405703046576481559587917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_789190a6683eae8f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1952846162821440102841 : Int) * (19043783932119206953088463763591172373598306172585405703046576481559587917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-37189580377439589656504305229821446243396916884882669840039379344819392730040304392610060972197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH2) = N3.frac (-37189580377439589656504305229821446243396916884882669840039379344819392730040304392610060972197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-37189580377439589656504305229821446243396916884882669840039379344819392730040304392610060972197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH2)) = N3.frac (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH2)) = q11EdgeS001G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 1 4 q11EdgeS001G036082E2AtanH2 q11EdgeS001G036082E2AtanH1 q11EdgeS001G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5a23edea8a08bc3 : q11EdgeS001G036082E2AtanH0 = N3.frac (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanH0_exact : hsum (-q11EdgeS001G036082E2AtanDown ^ 2) 0 6 = q11EdgeS001G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge8 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (-1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E2AtanH0 = N3.frac (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c5a23edea8a08bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E2AtanH1 = N3.frac (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9cc2ca43745c3dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1952846162821440102841 : Int) * (9599783179343853946149160033152337508311773877341421819569464749696836010694334052156300917198683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18746899745699449739117459182691384757993713808025219590063760587976059337362114505096406009887807971234474789149758403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH1) = N3.frac (-18746899745699449739117459182691384757993713808025219590063760587976059337362114505096406009887807971234474789149758403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18746899745699449739117459182691384757993713808025219590063760587976059337362114505096406009887807971234474789149758403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH1)) = N3.frac (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082E2AtanDown ^ 2)) * q11EdgeS001G036082E2AtanH1)) = q11EdgeS001G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E2AtanDown ^ 2) 0 5 q11EdgeS001G036082E2AtanH1 q11EdgeS001G036082E2AtanH0 q11EdgeS001G036082E2AtanH1_exact hBridge33
theorem q11EdgeS001G036082E2AtanP0_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_54416ca37f3bca9e : q11EdgeS001G036082E2AtanP1 = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP1_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP1 = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54416ca37f3bca9e
  have hBridge2 : q11EdgeS001G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP0 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1952846162821440102841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1952846162821440102841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP0 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 0 q11EdgeS001G036082E2AtanP0 q11EdgeS001G036082E2AtanP1 q11EdgeS001G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07531388314eeb09 : q11EdgeS001G036082E2AtanP2 = N3.frac (3813608135646422548966628135039432656271281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP2_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP2 = N3.frac (3813608135646422548966628135039432656271281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_07531388314eeb09
  have hBridge2 : q11EdgeS001G036082E2AtanP1 = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54416ca37f3bca9e
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1952846162821440102841 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3813608135646422548966628135039432656271281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP1 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (3813608135646422548966628135039432656271281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3813608135646422548966628135039432656271281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3813608135646422548966628135039432656271281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP1 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 1 q11EdgeS001G036082E2AtanP1 q11EdgeS001G036082E2AtanP2 q11EdgeS001G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0949b7840744a9c : q11EdgeS001G036082E2AtanP3 = N3.frac (7447390014201742322920408436229862154980631928431296868234809321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP3_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP3 = N3.frac (7447390014201742322920408436229862154980631928431296868234809321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0949b7840744a9c
  have hBridge2 : q11EdgeS001G036082E2AtanP2 = N3.frac (3813608135646422548966628135039432656271281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_07531388314eeb09
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3813608135646422548966628135039432656271281 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7447390014201742322920408436229862154980631928431296868234809321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP2 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (7447390014201742322920408436229862154980631928431296868234809321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7447390014201742322920408436229862154980631928431296868234809321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7447390014201742322920408436229862154980631928431296868234809321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP2 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 2 q11EdgeS001G036082E2AtanP2 q11EdgeS001G036082E2AtanP3 q11EdgeS001G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_52a1abb7ea8571cf : q11EdgeS001G036082E2AtanP4 = N3.frac (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP4_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP4 = N3.frac (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52a1abb7ea8571cf
  have hBridge2 : q11EdgeS001G036082E2AtanP3 = N3.frac (7447390014201742322920408436229862154980631928431296868234809321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0949b7840744a9c
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7447390014201742322920408436229862154980631928431296868234809321 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP3 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP3 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 3 q11EdgeS001G036082E2AtanP3 q11EdgeS001G036082E2AtanP4 q11EdgeS001G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0bdfa4354a1e30c : q11EdgeS001G036082E2AtanP5 = N3.frac (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP5_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP5 = N3.frac (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0bdfa4354a1e30c
  have hBridge2 : q11EdgeS001G036082E2AtanP4 = N3.frac (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52a1abb7ea8571cf
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14543607012268582808190999910425030596457358204674260941468739748562478996778265380961 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP4 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP4 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 4 q11EdgeS001G036082E2AtanP4 q11EdgeS001G036082E2AtanP5 q11EdgeS001G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e406b0396d3fc5e3 : q11EdgeS001G036082E2AtanP6 = N3.frac (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanP6_exact : (q11EdgeS001G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G036082E2AtanP6 = N3.frac (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e406b0396d3fc5e3
  have hBridge2 : q11EdgeS001G036082E2AtanP5 = N3.frac (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f0bdfa4354a1e30c
  have hBridge3 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44191019029 : Int) * (44191019029 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1952846162821440102841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E2AtanDown ^ 2) = (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanDown) := pow_two q11EdgeS001G036082E2AtanDown
  have hBridge10 : (q11EdgeS001G036082E2AtanDown ^ 2) = N3.frac (1952846162821440102841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28401427147491690889991969748689604332614481687831844833652535095622833186709873143254597543892193883410201 : Int) * (1952846162821440102841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E2AtanP5 * (q11EdgeS001G036082E2AtanDown ^ 2)) = N3.frac (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E2AtanP5 * (q11EdgeS001G036082E2AtanDown ^ 2)) = q11EdgeS001G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E2AtanDown ^ 2) 5 q11EdgeS001G036082E2AtanP5 q11EdgeS001G036082E2AtanP6 q11EdgeS001G036082E2AtanP5_exact hBridge19
def q11EdgeS001G036082E2AtanSeries : QI := ⟨((1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731 : Rat) / (45045 * 2 ^ 507)), ((1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G036082E2AtanShifted : QI := ⟨((585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G036082E2AtanPositive : QI := ⟨((2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G036082E2AtanValue : QI := ⟨((1369559522851 : Rat) / 1099511627776), ((1369559522853 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f9887b9fa07a6d53 : q11EdgeS001G036082E2AtanSeries.lo = N3.frac (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8e4cc183f655e6a : q11EdgeS001G036082E2AtanSeries.hi = N3.frac (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanSeries_exact : atser q11EdgeS001G036082E2AtanRatio = q11EdgeS001G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082E2AtanRatio q11EdgeS001G036082E2AtanDown q11EdgeS001G036082E2AtanUp q11EdgeS001G036082E2AtanH0 q11EdgeS001G036082E2AtanP6 q11EdgeS001G036082E2AtanSeries
    q11EdgeS001G036082E2AtanDown_exact q11EdgeS001G036082E2AtanUp_exact q11EdgeS001G036082E2AtanH0_exact q11EdgeS001G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2AtanDown = N3.frac (44191019029) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082E2AtanUp = N3.frac (88382038059) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082E2AtanH0 = N3.frac (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c5a23edea8a08bc3
  have hBridge7 : q11EdgeS001G036082E2AtanP6 = N3.frac (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e406b0396d3fc5e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44191019029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44191019029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44191019029 : Int) * (8719041994366740260375882473425156412656489266810392233494149784737555200709859310682131278673391084534043348341289757757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (385303350687710729650971037075798673839004293629952301325293784297513555645507307106266886306131927292602857204860811271442387357953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) = N3.frac (385303350687710729650971037075798673839004293629952301325293784297513555645507307106266886306131927292602857204860811271442387357953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44191019029 : Int) * (55463618023631827718277926174416584798272511497672139292836383481527645754841387037150362951669617898878356249504148673228481041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) = N3.frac (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat)) = N3.frac (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((385303350687710729650971037075798673839004293629952301325293784297513555645507307106266886306131927292602857204860811271442387357953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) - ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat))) = N3.frac (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((385303350687710729650971037075798673839004293629952301325293784297513555645507307106266886306131927292602857204860811271442387357953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2450993799499501470388469486684300471793652681921250796692871225815729463541766803435465619131488691890492438778078905833084908547596729189 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1513860299348820152143589296732112505181984136972237036028825628540339780241543353708774781152625757527345898930476827005477513894769601797049448103730047501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) + ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat))) = N3.frac (1513860299348820152143589296732112505181984136972237036028825628540339780241543353708774781152625757527345898930476827005477513894769601797049448103730047501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88382038059 : Int) * 549755813888 - (44191019029 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G036082E2AtanUp - q11EdgeS001G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1513860299348820152143589296732112505181984136972237036028825628540339780241543353708774781152625757527345898930476827005477513894769601797049448103730047501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) + ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G036082E2AtanUp - q11EdgeS001G036082E2AtanDown)) = N3.frac (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082E2AtanSeries.lo = N3.frac (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9887b9fa07a6d53
  have hBridge52 : q11EdgeS001G036082E2AtanSeries.hi = N3.frac (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e4cc183f655e6a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) - ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat))) = q11EdgeS001G036082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanH0) + ((q11EdgeS001G036082E2AtanDown * q11EdgeS001G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G036082E2AtanUp - q11EdgeS001G036082E2AtanDown)) = q11EdgeS001G036082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a3d23228af24e9c : q11EdgeS001G036082E2AtanShifted.lo = N3.frac (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2477255514238ef1 : q11EdgeS001G036082E2AtanShifted.hi = N3.frac (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanShifted_exact : atanS q11EdgeS001G036082E2AtanReduced = q11EdgeS001G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082E2AtanReduced q11EdgeS001G036082E2AtanRatio q11EdgeS001G036082E2AtanIndex q11EdgeS001G036082E2AtanSeries q11EdgeS001G036082E2AtanShifted
    q11EdgeS001G036082E2AtanIndex_exact q11EdgeS001G036082E2AtanRatio_exact q11EdgeS001G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G036082E2AtanSeries.lo = N3.frac (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9887b9fa07a6d53
  have hBridge9 : q11EdgeS001G036082E2AtanSeries.hi = N3.frac (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e4cc183f655e6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1513860299348803166756558765186922713088441414769967506015739914272318698643948450703592436708677949750605317713842025892876781807952178518633213258396767731 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G036082E2AtanSeries.lo) = N3.frac (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1513860299365985577369295335558111534383160061806519946592344137511342066038213870063161541694412767831605541977461007194975043353793705076404128378586229261 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G036082E2AtanSeries.hi) = N3.frac (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G036082E2AtanShifted.lo = N3.frac (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3d23228af24e9c
  have hBridge21 : q11EdgeS001G036082E2AtanShifted.hi = N3.frac (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2477255514238ef1
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G036082E2AtanSeries.lo) = q11EdgeS001G036082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G036082E2AtanSeries.hi) = q11EdgeS001G036082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G036082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9a9f10eafe24f506 : q11EdgeS001G036082E2AtanPositive.lo = N3.frac (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc9a3ed2e9f5245d : q11EdgeS001G036082E2AtanPositive.hi = N3.frac (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E2AtanPositive_exact : atanP q11EdgeS001G036082E2AtanMagnitude = q11EdgeS001G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082E2AtanMagnitude q11EdgeS001G036082E2AtanReduced q11EdgeS001G036082E2AtanShifted q11EdgeS001G036082E2AtanPositive
    q11EdgeS001G036082E2AtanReduced_exact q11EdgeS001G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2AtanMagnitude = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (7792586384001979481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165250062126979480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082E2AtanShifted.lo = N3.frac (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3d23228af24e9c
  have hBridge24 : q11EdgeS001G036082E2AtanShifted.hi = N3.frac (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2477255514238ef1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (585316260411642603457882971973020396099382672692406012384450066022650058670237811033086312486984316592827689226963960196700078637612066692396952685927082944967890377255549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082E2AtanShifted.hi) = N3.frac (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (585316260410003961084751816993891049328942271206074660460281147858796423847822670553369340728938047099331008872018110624674125882485860478654207849273042621929568025564547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082E2AtanShifted.lo) = N3.frac (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082E2AtanPositive.lo = N3.frac (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a9f10eafe24f506
  have hBridge46 : q11EdgeS001G036082E2AtanPositive.hi = N3.frac (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc9a3ed2e9f5245d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082E2AtanShifted.hi) = q11EdgeS001G036082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082E2AtanShifted.lo) = q11EdgeS001G036082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082E2AtanValue_exact : atanI q11EdgeS001G036082E2AtanArgument = q11EdgeS001G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082E2AtanArgument q11EdgeS001G036082E2AtanMagnitude q11EdgeS001G036082E2AtanPositive q11EdgeS001G036082E2AtanValue
    q11EdgeS001G036082E2AtanMagnitude_exact q11EdgeS001G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2AtanArgument = N3.frac (7792586384001979481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (7792586384001979481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7792586384001979481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082E2AtanPositive.lo = N3.frac (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a9f10eafe24f506
  have hBridge10 : q11EdgeS001G036082E2AtanPositive.hi = N3.frac (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc9a3ed2e9f5245d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1369559522851 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 311323326557270344484925956944498231169625792775373237767907089387251050669240678946237642524996069236842244716786963677414818309024898173995474761462951962030907857043456 rfl
  have hInt13 : (2241999776998086025689207924983205001475010981352018616263960862526253402533949402420112655738099588617948290509102091367048604890187261360228019479431186603797358613484931 : Int) * 1099511627776 < ((1369559522851 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1488601965589723192316149847420726424733677929929825168509862193765707285012504503240247969154939877526606127921469181325150993716236424214764089755913048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS001G036082E2AtanPositive.lo) = N3.frac (1369559522851) 1099511627776 := root129_rdn_cert (1369559522851 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1369559522853 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313104387329634523943951594961279101725360077816706576852347064159795924077221992499343566935508554027313441078493081673072096680523850827250574252290342237953751030693887 rfl
  have hInt17 : (2241999776999724668071338706423069315929456761860176091467646299303633029387753389315594419174554584022377398922447620672891799508504748298983593376211533538779478787762813 : Int) * 1099511627776 ≤ (1369559522853 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1486820904817359012857124209403945554177943644888491829425422218993162411604523189687142044744427392736134931559763063329493715344737471561508990265085657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS001G036082E2AtanPositive.hi) = N3.frac (1369559522853) 1099511627776 := root129_rup_cert (1369559522853 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082E2AtanValue.lo = N3.frac (1369559522851) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082E2AtanValue.hi = N3.frac (1369559522853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1369559522851 : Int) * 1099511627776 = (1369559522851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082E2AtanPositive.lo) = q11EdgeS001G036082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1369559522853 : Int) * 1099511627776 = (1369559522853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082E2AtanPositive.hi) = q11EdgeS001G036082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082E2 : EV := ⟨⟨((-316621344867 : Rat) / 549755813888), ((-633242689615 : Rat) / 1099511627776)⟩, ⟨((-477437958925 : Rat) / 549755813888), ((-1909751835111 : Rat) / 2199023255552)⟩, ⟨((1369559522851 : Rat) / 1099511627776), ((1369559522853 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082E2AtU_exact : edge q11EdgeS001G036082E2U q11EdgeS001G036082Y = q11EdgeS001G036082E2 := by
  refine q11Edge082_exact q11EdgeS001G036082E2U q11EdgeS001G036082Y q11EdgeS001G036082E2LogArgument q11EdgeS001G036082E2AtanArgument q11EdgeS001G036082E2LogValue q11EdgeS001G036082E2AtanValue q11EdgeS001G036082E2
    q11EdgeS001G036082E2LogArgument_exact q11EdgeS001G036082E2AtanArgument_exact q11EdgeS001G036082E2LogValue_exact q11EdgeS001G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E2U = N3.frac (7792586384001979481) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (7792586384001979481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7792586384001979481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082E2LogValue.lo = N3.frac (-477437958925) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G036082E2LogValue.hi = N3.frac (-1909751835111) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-477437958925 : Int) * (549755813888 : Int) = (-477437958925 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) = N3.frac (-477437958925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1909751835111 : Int) * (2199023255552 : Int) = (-1909751835111 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) = N3.frac (-1909751835111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082E2AtanValue.lo = N3.frac (1369559522851) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082E2AtanValue.hi = N3.frac (1369559522853) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-477437958925 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1027193772813 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1027193772813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7792586384001979481 : Int) * (-1027193772813 : Int) * (10774469259861615137112719360000 : Int) = (-8004496207754206488748601650053 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8004496207754206488748601650053) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1369559522851 : Int) * (538723462993080756855635968 : Int) = (89957336983905658841640625 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.lo) = N3.frac (89957336983905658841640625) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8004496207754206488748601650053 : Int) * 538723462993080756855635968 + (89957336983905658841640625 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-6205349468076093311915789150053 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.lo)) = N3.frac (-6205349468076093311915789150053) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1909751835111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4108775090663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4108775090663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7792586384001979481 : Int) * (-4108775090663 : Int) * (43097877039446460548450877440000 : Int) = (-32017984826426992574817240685903 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (-32017984826426992574817240685903) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1369559522853 : Int) * (538723462993080756855635968 : Int) = (89957336984037025657734375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.hi) = N3.frac (89957336984037025657734375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32017984826426992574817240685903 : Int) * 538723462993080756855635968 + (89957336984037025657734375 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (-24821397867704030522198490685903 : Int) * 43097877039446460548450877440000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.hi)) = N3.frac (-24821397867704030522198490685903) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-633242689734 : Int) * 10774469259861615137112719360000 ≤ (-6205349468076093311915789150053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7788269631391388859121503567872 rfl
  have hInt80 : (-6205349468076093311915789150053 : Int) * 1099511627776 < ((-633242689734 : Int)+1) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2986199628470226277991215792127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.lo))) = N3.frac (-633242689734) 1099511627776 := root129_rdn_cert (-633242689734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-633242689615 : Int)-1) * 43097877039446460548450877440000 < (-24821397867704030522198490685903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3733906274018316133194396598271 rfl
  have hInt84 : (-24821397867704030522198490685903 : Int) * 1099511627776 ≤ (-633242689615 : Int) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39363970765428144415256480841728 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.hi))) = N3.frac (-633242689615) 1099511627776 := root129_rup_cert (-633242689615 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082E2.g.lo = N3.frac (-316621344867) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-633242689734 : Int) * 549755813888 = (-316621344867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.lo))) = q11EdgeS001G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082E2.g.hi = N3.frac (-633242689615) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-633242689615 : Int) * 1099511627776 = (-633242689615 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E2AtanValue.hi))) = q11EdgeS001G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082E2.l.lo = N3.frac (-477437958925) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-477437958925 : Int) * 549755813888 = (-477437958925 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.lo) = q11EdgeS001G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082E2.l.hi = N3.frac (-1909751835111) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1909751835111 : Int) * 2199023255552 = (-1909751835111 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E2LogValue.hi) = q11EdgeS001G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082E2.a.lo = N3.frac (1369559522851) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1369559522851 : Int) * 1099511627776 = (1369559522851 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082E2AtanValue.lo = q11EdgeS001G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082E2.a.hi = N3.frac (1369559522853) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1369559522853 : Int) * 1099511627776 = (1369559522853 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082E2AtanValue.hi = q11EdgeS001G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082E2_exact : edge (q11EdgeS001G036082X - 2) q11EdgeS001G036082Y = q11EdgeS001G036082E2 := by
  rw [q11EdgeS001G036082E2U_exact]
  exact q11EdgeS001G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
