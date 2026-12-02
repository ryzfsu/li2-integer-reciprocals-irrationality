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
def q11EdgeS001G036082P01U : Rat := ((19820192589672551303 : Rat) / 9799322706259422500)
def q11EdgeS001G036082P01LogArgument : Rat := ((394565758328771629025217018439166997809 : Rat) / 96026725501411492025461870033506250000)
def q11EdgeS001G036082P01AtanArgument : Rat := ((19820192589672551303 : Rat) / 1313668160937500000)
theorem q11EdgeS001G036082P01U_exact : q11EdgeS001G036082X - pinnedEdge 1 = q11EdgeS001G036082P01U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (12 : Int) * 19598645412518845000) * (9799322706259422500 : Int) = (19820192589672551303 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 1) = N3.frac (19820192589672551303) (9799322706259422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P01U = N3.frac (19820192589672551303) (9799322706259422500) := rfl
  have hInt9 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19820192589672551303 : Int) * 9799322706259422500 = (19820192589672551303 : Int) * 9799322706259422500 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 1) = q11EdgeS001G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P01LogArgument_exact : q11EdgeS001G036082P01U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P01LogArgument := by
  have hBridge1 : q11EdgeS001G036082P01U = N3.frac (19820192589672551303) (9799322706259422500) := rfl
  have hInt2 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19820192589672551303 : Int) * (19820192589672551303 : Int) * (96026725501411492025461870033506250000 : Int) = (392840034291710715624338112189166997809 : Int) * 9799322706259422500 * 9799322706259422500 := rfl
  have hBridge6 : (q11EdgeS001G036082P01U * q11EdgeS001G036082P01U) = N3.frac (392840034291710715624338112189166997809) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01U ^ 2) = (q11EdgeS001G036082P01U * q11EdgeS001G036082P01U) := pow_two q11EdgeS001G036082P01U
  have hBridge8 : (q11EdgeS001G036082P01U ^ 2) = N3.frac (392840034291710715624338112189166997809) (96026725501411492025461870033506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt10 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525467264375000 : Int) * (525467264375000 : Int) * (15364276080225838724073899205361 : Int) = (276115845929746144140625000000 : Int) * 3919729082503769 * 3919729082503769 := rfl
  have hBridge14 : (q11EdgeS001G036082Y * q11EdgeS001G036082Y) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G036082Y ^ 2) = (q11EdgeS001G036082Y * q11EdgeS001G036082Y) := pow_two q11EdgeS001G036082Y
  have hBridge16 : (q11EdgeS001G036082Y ^ 2) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := hBridge15.trans hBridge14
  have hInt17 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((392840034291710715624338112189166997809 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 96026725501411492025461870033506250000) * (96026725501411492025461870033506250000 : Int) = (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P01U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P01LogArgument = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := rfl
  have hInt23 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 = (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P01U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P01AtanArgument_exact : q11EdgeS001G036082P01U / q11EdgeS001G036082Y = q11EdgeS001G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P01U = N3.frac (19820192589672551303) (9799322706259422500) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19820192589672551303 : Int) * 3919729082503769 * (1313668160937500000 : Int) = (19820192589672551303 : Int) * 9799322706259422500 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P01U / q11EdgeS001G036082Y) = N3.frac (19820192589672551303) (1313668160937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P01AtanArgument = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hInt10 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19820192589672551303 : Int) * 1313668160937500000 = (19820192589672551303 : Int) * 1313668160937500000 := rfl
  have hBridge13 : (q11EdgeS001G036082P01U / q11EdgeS001G036082Y) = q11EdgeS001G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P01LogK : Int := 2
def q11EdgeS001G036082P01LogDown : Rat := ((1129450257049 : Rat) / 1099511627776)
def q11EdgeS001G036082P01LogUp : Rat := ((564725128525 : Rat) / 549755813888)
def q11EdgeS001G036082P01LogY : Rat := ((29938629273 : Rat) / 2228961884825)
theorem q11EdgeS001G036082P01LogK_exact : logRed q11EdgeS001G036082P01LogArgument = q11EdgeS001G036082P01LogK := by
  have hBridge1 : q11EdgeS001G036082P01LogArgument = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := rfl
  have hInt2 : (96026725501411492025461870033506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17086012719957294418140709119372855089 : Int) * 394565758328771629025217018439166997809 + (-70204992729507308335984949400350569590 : Int) * 96026725501411492025461870033506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P01LogArgument.num = (394565758328771629025217018439166997809 : Int) ∧ q11EdgeS001G036082P01LogArgument.den = (96026725501411492025461870033506250000 : Nat) := N3.canonical hInt2 (17086012719957294418140709119372855089) (-70204992729507308335984949400350569590) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 394565758328771629025217018439166997809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (394565758328771629025217018439166997809 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 394565758328771629025217018439166997809 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96026725501411492025461870033506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96026725501411492025461870033506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96026725501411492025461870033506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (394565758328771629025217018439166997809 : Int) * 1 * (384106902005645968101847480134025000000 : Int) = (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P01LogArgument / pow2z (2 : Int)) = N3.frac (394565758328771629025217018439166997809) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (394565758328771629025217018439166997809 : Int) * 3 ≤ (4 : Int) * 384106902005645968101847480134025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352730333036268985331738865218599006573 rfl
  have hBridge42 : (q11EdgeS001G036082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt45 : (2 : Int) * 384106902005645968101847480134025000000 ≤ (394565758328771629025217018439166997809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415483470975022950871956095049450993427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 394565758328771629025217018439166997809 : Int) - (Nat.log2 96026725501411492025461870033506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G036082P01LogDown_exact : rdn (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK) = q11EdgeS001G036082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogArgument = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := rfl
  have hInt10 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394565758328771629025217018439166997809 : Int) * 1 * (384106902005645968101847480134025000000 : Int) = (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK) = N3.frac (394565758328771629025217018439166997809) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (384106902005645968101847480134025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129450257049 : Int) * 384106902005645968101847480134025000000 ≤ (394565758328771629025217018439166997809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167630882161481046538455373480390542784 rfl
  have hInt18 : (394565758328771629025217018439166997809 : Int) * 1099511627776 < ((1129450257049 : Int)+1) * 384106902005645968101847480134025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216476019844164921563392106653634457215 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK)) = N3.frac (1129450257049) 1099511627776 := root129_rdn_cert (1129450257049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P01LogDown = N3.frac (1129450257049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129450257049 : Int) * 1099511627776 = (1129450257049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK)) = q11EdgeS001G036082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P01LogUp_exact : rup (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK) = q11EdgeS001G036082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogArgument = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := rfl
  have hInt10 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394565758328771629025217018439166997809 : Int) * 1 * (384106902005645968101847480134025000000 : Int) = (394565758328771629025217018439166997809 : Int) * 96026725501411492025461870033506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK) = N3.frac (394565758328771629025217018439166997809) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (384106902005645968101847480134025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129450257050 : Int)-1) * 384106902005645968101847480134025000000 < (394565758328771629025217018439166997809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167630882161481046538455373480390542783 rfl
  have hInt18 : (394565758328771629025217018439166997809 : Int) * 1099511627776 ≤ (1129450257050 : Int) * 384106902005645968101847480134025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216476019844164921563392106653634457216 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK)) = N3.frac (1129450257050) 1099511627776 := root129_rup_cert (1129450257050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P01LogUp = N3.frac (564725128525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129450257050 : Int) * 549755813888 = (564725128525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P01LogArgument / pow2z q11EdgeS001G036082P01LogK)) = q11EdgeS001G036082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P01LogY_exact : logCoordinate q11EdgeS001G036082P01LogDown = q11EdgeS001G036082P01LogY := by
  have hBridge1 : q11EdgeS001G036082P01LogDown = N3.frac (1129450257049) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129450257049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29938629273 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P01LogDown - (1 : Rat)) = N3.frac (29938629273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129450257049 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228961884825 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P01LogDown + (1 : Rat)) = N3.frac (2228961884825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29938629273 : Int) * 1099511627776 * (2228961884825 : Int) = (29938629273 : Int) * 1099511627776 * (2228961884825 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P01LogDown - (1 : Rat)) / (q11EdgeS001G036082P01LogDown + (1 : Rat))) = N3.frac (29938629273) (2228961884825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P01LogDown = ((q11EdgeS001G036082P01LogDown - (1 : Rat)) / (q11EdgeS001G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P01LogDown = N3.frac (29938629273) (2228961884825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt23 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29938629273 : Int) * 2228961884825 = (29938629273 : Int) * 2228961884825 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P01LogDown = q11EdgeS001G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P01LogH0 : Rat := ((33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524 : Rat) / 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875)
def q11EdgeS001G036082P01LogH1 : Rat := ((6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843 : Rat) / 20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625)
def q11EdgeS001G036082P01LogH2 : Rat := ((269832652508054996913335888145161569565184276147914280957116292772459039264 : Rat) / 1348989402415457518909800619312103206541850796051163849967781625815185546875)
def q11EdgeS001G036082P01LogH3 : Rat := ((271558998158066010514751531656243044920437586636887 : Rat) / 1900646252438513169377962167247782818458245030078125)
def q11EdgeS001G036082P01LogH4 : Rat := ((54659048817733497410663636 : Rat) / 491858837316259039962781875)
def q11EdgeS001G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P01LogP1 : Rat := ((896321522746132508529 : Rat) / 4968271084002616565280625)
def q11EdgeS001G036082P01LogP2 : Rat := ((803392272137945735873496242559778257743841 : Rat) / 24683717564136534667246261912308867772185000390625)
def q11EdgeS001G036082P01LogP3 : Rat := ((720097784725158807274640637428632240430251054934407205229719889 : Rat) / 122635400219587047173618238119282109685622799641014895451616511437744140625)
def q11EdgeS001G036082P01LogP4 : Rat := ((645439142930971060331269127832807088772341502162542150234726722133774086483573433281 : Rat) / 609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625)
def q11EdgeS001G036082P01LogP5 : Rat := ((578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649 : Rat) / 3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625)
def q11EdgeS001G036082P01LogP6 : Rat := ((518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321 : Rat) / 15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625)
theorem q11EdgeS001G036082P01LogH6_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 6 0 = q11EdgeS001G036082P01LogH6 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P01LogH5_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 5 1 = q11EdgeS001G036082P01LogH5 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4968271084002616565280625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH6)) = q11EdgeS001G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 5 0 q11EdgeS001G036082P01LogH6 q11EdgeS001G036082P01LogH5 q11EdgeS001G036082P01LogH6_exact hBridge32
theorem q11EdgeS001G036082P01LogH4_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 4 2 = q11EdgeS001G036082P01LogH4 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH4 = N3.frac (54659048817733497410663636) (491858837316259039962781875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54650981924028782218086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (1 : Int) * (54650981924028782218086875 : Int) = (896321522746132508529 : Int) * 4968271084002616565280625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH5) = N3.frac (896321522746132508529) (54650981924028782218086875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54650981924028782218086875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491858837316259039962781875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54650981924028782218086875 + (896321522746132508529 : Int) * 9) * (491858837316259039962781875 : Int) = (54659048817733497410663636 : Int) * 9 * 54650981924028782218086875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH5)) = N3.frac (54659048817733497410663636) (491858837316259039962781875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491858837316259039962781875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491858837316259039962781875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54659048817733497410663636 : Int) * 491858837316259039962781875 = (54659048817733497410663636 : Int) * 491858837316259039962781875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH5)) = q11EdgeS001G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 4 1 q11EdgeS001G036082P01LogH5 q11EdgeS001G036082P01LogH4 q11EdgeS001G036082P01LogH5_exact hBridge32
theorem q11EdgeS001G036082P01LogH3_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 3 3 = q11EdgeS001G036082P01LogH3 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH3 = N3.frac (271558998158066010514751531656243044920437586636887) (1900646252438513169377962167247782818458245030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH4 = N3.frac (54659048817733497410663636) (491858837316259039962781875) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491858837316259039962781875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271520893205501881339708881035397545494035004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (54659048817733497410663636 : Int) * (271520893205501881339708881035397545494035004296875 : Int) = (5443564652018453577521517263642775200368905716 : Int) * 4968271084002616565280625 * 491858837316259039962781875 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH4) = N3.frac (5443564652018453577521517263642775200368905716) (271520893205501881339708881035397545494035004296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271520893205501881339708881035397545494035004296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1900646252438513169377962167247782818458245030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271520893205501881339708881035397545494035004296875 + (5443564652018453577521517263642775200368905716 : Int) * 7) * (1900646252438513169377962167247782818458245030078125 : Int) = (271558998158066010514751531656243044920437586636887 : Int) * 7 * 271520893205501881339708881035397545494035004296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH4)) = N3.frac (271558998158066010514751531656243044920437586636887) (1900646252438513169377962167247782818458245030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1900646252438513169377962167247782818458245030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1900646252438513169377962167247782818458245030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271558998158066010514751531656243044920437586636887 : Int) * 1900646252438513169377962167247782818458245030078125 = (271558998158066010514751531656243044920437586636887 : Int) * 1900646252438513169377962167247782818458245030078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH4)) = q11EdgeS001G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 3 2 q11EdgeS001G036082P01LogH4 q11EdgeS001G036082P01LogH3 q11EdgeS001G036082P01LogH4_exact hBridge32
theorem q11EdgeS001G036082P01LogH2_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 2 4 = q11EdgeS001G036082P01LogH2 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH2 = N3.frac (269832652508054996913335888145161569565184276147914280957116292772459039264) (1348989402415457518909800619312103206541850796051163849967781625815185546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH3 = N3.frac (271558998158066010514751531656243044920437586636887) (1900646252438513169377962167247782818458245030078125) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1900646252438513169377962167247782818458245030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (271558998158066010514751531656243044920437586636887 : Int) * (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) = (34772024963493131375764282740928256814116937681510963559967609421929889 : Int) * 4968271084002616565280625 * 1900646252438513169377962167247782818458245030078125 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH3) = N3.frac (34772024963493131375764282740928256814116937681510963559967609421929889) (1348989402415457518909800619312103206541850796051163849967781625815185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1348989402415457518909800619312103206541850796051163849967781625815185546875 + (34772024963493131375764282740928256814116937681510963559967609421929889 : Int) * 5) * (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) = (269832652508054996913335888145161569565184276147914280957116292772459039264 : Int) * 5 * 1348989402415457518909800619312103206541850796051163849967781625815185546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH3)) = N3.frac (269832652508054996913335888145161569565184276147914280957116292772459039264) (1348989402415457518909800619312103206541850796051163849967781625815185546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269832652508054996913335888145161569565184276147914280957116292772459039264 : Int) * 1348989402415457518909800619312103206541850796051163849967781625815185546875 = (269832652508054996913335888145161569565184276147914280957116292772459039264 : Int) * 1348989402415457518909800619312103206541850796051163849967781625815185546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH3)) = q11EdgeS001G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 2 3 q11EdgeS001G036082P01LogH3 q11EdgeS001G036082P01LogH2 q11EdgeS001G036082P01LogH3_exact hBridge32
theorem q11EdgeS001G036082P01LogH1_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 1 5 = q11EdgeS001G036082P01LogH1 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH1 = N3.frac (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843) (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH2 = N3.frac (269832652508054996913335888145161569565184276147914280957116292772459039264) (1348989402415457518909800619312103206541850796051163849967781625815185546875) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1348989402415457518909800619312103206541850796051163849967781625815185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (269832652508054996913335888145161569565184276147914280957116292772459039264 : Int) * (6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875 : Int) = (241856813982647885991935563585133633203886403401044709177408435770604560356057894977949625882656 : Int) * 4968271084002616565280625 * 1348989402415457518909800619312103206541850796051163849967781625815185546875 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH2) = N3.frac (241856813982647885991935563585133633203886403401044709177408435770604560356057894977949625882656) (6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875 + (241856813982647885991935563585133633203886403401044709177408435770604560356057894977949625882656 : Int) * 3) * (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 : Int) = (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843 : Int) * 3 * 6702145040646687064664236973789418320987090117984462880505020276345043084560748892214845428466796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH2)) = N3.frac (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843) (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843 : Int) * 20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 = (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843 : Int) * 20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH2)) = q11EdgeS001G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 1 4 q11EdgeS001G036082P01LogH2 q11EdgeS001G036082P01LogH1 q11EdgeS001G036082P01LogH2_exact hBridge32
theorem q11EdgeS001G036082P01LogH0_exact : hsum (q11EdgeS001G036082P01LogY ^ 2) 0 6 = q11EdgeS001G036082P01LogH0 := by
  have hBridge1 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt2 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge6 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge8 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P01LogH0 = N3.frac (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524) (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P01LogH1 = N3.frac (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843) (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625) := rfl
  have hInt19 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (896321522746132508529 : Int) * (6702870611088635008322212780480173721886701777194666014632552501652354898241817065899779277344444843 : Int) * (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) = (2002642397633755023652907609376594204879223090918753040087167442294025225172142191419403986786785912211744164763489188649 : Int) * 4968271084002616565280625 * 20106435121940061193992710921368254962961270353953388641515060829035129253682246676644536285400390625 := rfl
  have hBridge23 : ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH1) = N3.frac (2002642397633755023652907609376594204879223090918753040087167442294025225172142191419403986786785912211744164763489188649) (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 + (2002642397633755023652907609376594204879223090918753040087167442294025225172142191419403986786785912211744164763489188649 : Int) * 1) * (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) = (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524 : Int) * 1 * 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH1)) = N3.frac (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524) (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524 : Int) * 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 = (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524 : Int) * 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P01LogY ^ 2) * q11EdgeS001G036082P01LogH1)) = q11EdgeS001G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 0 5 q11EdgeS001G036082P01LogH1 q11EdgeS001G036082P01LogH0 q11EdgeS001G036082P01LogH1_exact hBridge32
theorem q11EdgeS001G036082P01LogP0_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P01LogP0 := by
  have hBridge1 : q11EdgeS001G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P01LogP1_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P01LogP1 := by
  have hBridge1 : q11EdgeS001G036082P01LogP1 = N3.frac (896321522746132508529) (4968271084002616565280625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (896321522746132508529 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 1 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP0 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (896321522746132508529 : Int) * 4968271084002616565280625 = (896321522746132508529 : Int) * 4968271084002616565280625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP0 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 0 q11EdgeS001G036082P01LogP0 q11EdgeS001G036082P01LogP1 q11EdgeS001G036082P01LogP0_exact hBridge19
theorem q11EdgeS001G036082P01LogP2_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P01LogP2 := by
  have hBridge1 : q11EdgeS001G036082P01LogP2 = N3.frac (803392272137945735873496242559778257743841) (24683717564136534667246261912308867772185000390625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP1 = N3.frac (896321522746132508529) (4968271084002616565280625) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24683717564136534667246261912308867772185000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (896321522746132508529 : Int) * (896321522746132508529 : Int) * (24683717564136534667246261912308867772185000390625 : Int) = (803392272137945735873496242559778257743841 : Int) * 4968271084002616565280625 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP1 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (803392272137945735873496242559778257743841) (24683717564136534667246261912308867772185000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24683717564136534667246261912308867772185000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24683717564136534667246261912308867772185000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (803392272137945735873496242559778257743841 : Int) * 24683717564136534667246261912308867772185000390625 = (803392272137945735873496242559778257743841 : Int) * 24683717564136534667246261912308867772185000390625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP1 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 1 q11EdgeS001G036082P01LogP1 q11EdgeS001G036082P01LogP2 q11EdgeS001G036082P01LogP1_exact hBridge19
theorem q11EdgeS001G036082P01LogP3_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P01LogP3 := by
  have hBridge1 : q11EdgeS001G036082P01LogP3 = N3.frac (720097784725158807274640637428632240430251054934407205229719889) (122635400219587047173618238119282109685622799641014895451616511437744140625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP2 = N3.frac (803392272137945735873496242559778257743841) (24683717564136534667246261912308867772185000390625) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (24683717564136534667246261912308867772185000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122635400219587047173618238119282109685622799641014895451616511437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (803392272137945735873496242559778257743841 : Int) * (896321522746132508529 : Int) * (122635400219587047173618238119282109685622799641014895451616511437744140625 : Int) = (720097784725158807274640637428632240430251054934407205229719889 : Int) * 24683717564136534667246261912308867772185000390625 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP2 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (720097784725158807274640637428632240430251054934407205229719889) (122635400219587047173618238119282109685622799641014895451616511437744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122635400219587047173618238119282109685622799641014895451616511437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122635400219587047173618238119282109685622799641014895451616511437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (720097784725158807274640637428632240430251054934407205229719889 : Int) * 122635400219587047173618238119282109685622799641014895451616511437744140625 = (720097784725158807274640637428632240430251054934407205229719889 : Int) * 122635400219587047173618238119282109685622799641014895451616511437744140625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP2 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 2 q11EdgeS001G036082P01LogP2 q11EdgeS001G036082P01LogP3 q11EdgeS001G036082P01LogP2_exact hBridge19
theorem q11EdgeS001G036082P01LogP4_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P01LogP4 := by
  have hBridge1 : q11EdgeS001G036082P01LogP4 = N3.frac (645439142930971060331269127832807088772341502162542150234726722133774086483573433281) (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP3 = N3.frac (720097784725158807274640637428632240430251054934407205229719889) (122635400219587047173618238119282109685622799641014895451616511437744140625) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (122635400219587047173618238119282109685622799641014895451616511437744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (720097784725158807274640637428632240430251054934407205229719889 : Int) * (896321522746132508529 : Int) * (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 : Int) = (645439142930971060331269127832807088772341502162542150234726722133774086483573433281 : Int) * 122635400219587047173618238119282109685622799641014895451616511437744140625 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP3 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (645439142930971060331269127832807088772341502162542150234726722133774086483573433281) (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (645439142930971060331269127832807088772341502162542150234726722133774086483573433281 : Int) * 609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 = (645439142930971060331269127832807088772341502162542150234726722133774086483573433281 : Int) * 609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP3 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 3 q11EdgeS001G036082P01LogP3 q11EdgeS001G036082P01LogP4 q11EdgeS001G036082P01LogP3_exact hBridge19
theorem q11EdgeS001G036082P01LogP5_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P01LogP5 := by
  have hBridge1 : q11EdgeS001G036082P01LogP5 = N3.frac (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649) (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP4 = N3.frac (645439142930971060331269127832807088772341502162542150234726722133774086483573433281) (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (645439142930971060331269127832807088772341502162542150234726722133774086483573433281 : Int) * (896321522746132508529 : Int) * (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 : Int) = (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649 : Int) * 609285912786062460424021543071765301907917283453132989136820025122276644050977172019531402587890625 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP4 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649) (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649 : Int) * 3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 = (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649 : Int) * 3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP4 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 4 q11EdgeS001G036082P01LogP4 q11EdgeS001G036082P01LogP5 q11EdgeS001G036082P01LogP4_exact hBridge19
theorem q11EdgeS001G036082P01LogP6_exact : (q11EdgeS001G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P01LogP6 := by
  have hBridge1 : q11EdgeS001G036082P01LogP6 = N3.frac (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321) (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625) := rfl
  have hBridge2 : q11EdgeS001G036082P01LogP5 = N3.frac (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649) (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625) := rfl
  have hBridge3 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hInt4 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge8 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge10 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge9.trans hBridge8
  have hInt11 : (3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578520995431846648551970183581587047428920573171536827489136565691349712155578574379355412007933544953649 : Int) * (896321522746132508529 : Int) * (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 : Int) = (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321 : Int) * 3027097582385134236707930534233860244188974089145733126569636885115916843452584695025811879028290514824580883884429931640625 * 4968271084002616565280625 := rfl
  have hBridge15 : (q11EdgeS001G036082P01LogP5 * (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321) (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321 : Int) * 15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 = (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321 : Int) * 15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 := rfl
  have hBridge19 : (q11EdgeS001G036082P01LogP5 * (q11EdgeS001G036082P01LogY ^ 2)) = q11EdgeS001G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01LogY ^ 2) 5 q11EdgeS001G036082P01LogP5 q11EdgeS001G036082P01LogP6 q11EdgeS001G036082P01LogP5_exact hBridge19
def q11EdgeS001G036082P01LogPositive : QI := ⟨((776892525077 : Rat) / 549755813888), ((388446262539 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082P01LogPositive_exact : logPos q11EdgeS001G036082P01LogArgument q11EdgeS001G036082P01LogK = q11EdgeS001G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P01LogArgument q11EdgeS001G036082P01LogK q11EdgeS001G036082P01LogDown q11EdgeS001G036082P01LogUp q11EdgeS001G036082P01LogY q11EdgeS001G036082P01LogH0 q11EdgeS001G036082P01LogP6 q11EdgeS001G036082P01LogPositive
    q11EdgeS001G036082P01LogDown_exact q11EdgeS001G036082P01LogUp_exact q11EdgeS001G036082P01LogY_exact q11EdgeS001G036082P01LogH0_exact q11EdgeS001G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01LogDown = N3.frac (1129450257049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P01LogUp = N3.frac (564725128525) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P01LogY = N3.frac (29938629273) (2228961884825) := rfl
  have hBridge7 : q11EdgeS001G036082P01LogH0 = N3.frac (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524) (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875) := rfl
  have hBridge8 : q11EdgeS001G036082P01LogP6 = N3.frac (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321) (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129450257049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129450257048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228961884825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228961884824 rfl
  have hInt15 : (0 : Int) * 2228961884825 ≤ (29938629273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29938629273 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G036082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29938629273 : Int) * (33300076048634110358810888784181839280283594203693983145306092903717379303203603787475350073297982448982601466893492737235524 : Int) * (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) = (996958631582763348054608208425253792831679665168365808528029605552490702525735755030803186470361672998950741344430262036212355921894052 : Int) * 2228961884825 * 33298073406236476603787235876572462686078714980603064392266005736275085277978431645283930669311195663070389722728729248046875 := rfl
  have hBridge21 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0) = N3.frac (996958631582763348054608208425253792831679665168365808528029605552490702525735755030803186470361672998950741344430262036212355921894052) (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (996958631582763348054608208425253792831679665168365808528029605552490702525735755030803186470361672998950741344430262036212355921894052 : Int) * (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) = (1993917263165526696109216416850507585663359330336731617056059211104981405051471510061606372940723345997901482688860524072424711843788104 : Int) * 1 * 74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) = N3.frac (1993917263165526696109216416850507585663359330336731617056059211104981405051471510061606372940723345997901482688860524072424711843788104) (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33522341620723401699569569791691545296330508561633797404876221441068087120677123778605884293366878340246452437907073590394264536911321726396371424198150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29938629273 : Int) * (518540819566081156858958900585390472027918468395339263377289595542899346489096846464737973892922133919241875879571717402172321 : Int) * (33522341620723401699569569791691545296330508561633797404876221441068087120677123778605884293366878340246452437907073590394264536911321726396371424198150634765625 : Int) = (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 2228961884825 * 15039441387018290778129555444535659926335729625427197508729935507666083682053938945198842468666383576255306655345410832397302941131651401519775390625 := rfl
  have hBridge31 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) = N3.frac (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633) (33522341620723401699569569791691545296330508561633797404876221441068087120677123778605884293366878340246452437907073590394264536911321726396371424198150634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228961884825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29938629273 : Int) * (29938629273 : Int) * (4968271084002616565280625 : Int) = (896321522746132508529 : Int) * 2228961884825 * 2228961884825 := rfl
  have hBridge36 : (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) = N3.frac (896321522746132508529) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G036082P01LogY ^ 2) = (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogY) := pow_two q11EdgeS001G036082P01LogY
  have hBridge38 : (q11EdgeS001G036082P01LogY ^ 2) = N3.frac (896321522746132508529) (4968271084002616565280625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4968271084002616565280625 - (896321522746132508529 : Int) * 1) * (4968271084002616565280625 : Int) = (4967374762479870432772096 : Int) * 1 * 4968271084002616565280625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2)) = N3.frac (4967374762479870432772096) (4968271084002616565280625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33522341620723401699569569791691545296330508561633797404876221441068087120677123778605884293366878340246452437907073590394264536911321726396371424198150634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4968271084002616565280625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33516293883838783865238198715379439008242296936093725970529019303283481401830067210131868086094956888300339702349268592346697414716875079680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4967374762479870432772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 4968271084002616565280625 * (33516293883838783865238198715379439008242296936093725970529019303283481401830067210131868086094956888300339702349268592346697414716875079680000000000000000000000 : Int) = (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 33522341620723401699569569791691545296330508561633797404876221441068087120677123778605884293366878340246452437907073590394264536911321726396371424198150634765625 * (4967374762479870432772096 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))) = N3.frac (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633) (33516293883838783865238198715379439008242296936093725970529019303283481401830067210131868086094956888300339702349268592346697414716875079680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33516293883838783865238198715379439008242296936093725970529019303283481401830067210131868086094956888300339702349268592346697414716875079680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * (16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 : Int) = (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 1 * 33516293883838783865238198715379439008242296936093725970529019303283481401830067210131868086094956888300339702349268592346697414716875079680000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2)))) = N3.frac (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633) (16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G036082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G036082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G036082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G036082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564725128525 : Int) * 1099511627776 - (1129450257049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129450257049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129450257049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129450257049 : Int) = (1 : Int) * 1099511627776 * (1129450257049 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) / q11EdgeS001G036082P01LogDown) = N3.frac (1) (1129450257049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1993917263165526696109216416850507585663359330336731617056059211104981405051471510061606372940723345997901482688860524072424711843788104 : Int) * 16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 - (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875) * (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Int) = (4952267145760685739338409107109938933130918494745625108357744334637624061869029854076276741660119605891004880215240308147171162453762476256949580991945083494029 : Int) * 74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 * 16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) = N3.frac (4952267145760685739338409107109938933130918494745625108357744334637624061869029854076276741660119605891004880215240308147171162453762476256949580991945083494029) (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G036082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4952267145760685739338409107109938933130918494745625108357744334637624061869029854076276741660119605891004880215240308147171162453762476256949580991945083494029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000) * (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Int) = (260501237838175999500620678612227322008127102964812933485237942657922316385240549372863087288099145139954865445883725646911562732218306277312950352762240506306189 : Int) * 184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogK : Rat) * L2.lo)) = N3.frac (260501237838175999500620678612227322008127102964812933485237942657922316385240549372863087288099145139954865445883725646911562732218306277312950352762240506306189) (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1993917263165526696109216416850507585663359330336731617056059211104981405051471510061606372940723345997901482688860524072424711843788104 : Int) * 16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 + (15524401359906488480631331673369668021990327531158029407313579128518976702091044622901190867465348366064241043175578441319559763280952633 : Int) * 74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875) * (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) = (990453429152137147867750128787971375175498476808487848210845624368661907703198150563420831829513121774541741282864909162244915151342467796531722261347452890391 : Int) * 74220136460606064800444612012721817489453994831478969722956079298701975955890414065769495926952506469631741523020737486903667449951171875 * 16758146941919391932619099357689719504121148468046862985264509651641740700915033605065934043047478444150169851174634296173348707358437539840000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) = N3.frac (990453429152137147867750128787971375175498476808487848210845624368661907703198150563420831829513121774541741282864909162244915151342467796531722261347452890391) (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129450257049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((990453429152137147867750128787971375175498476808487848210845624368661907703198150563420831829513121774541741282864909162244915151342467796531722261347452890391 : Int) * 1129450257049 + (1 : Int) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000) * (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) = (990453429184779509089173257431265211960553088475727347239095757490901451104906449006288304927484667690001962234652096055546603331674241748531722261347452890391 : Int) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 * 1129450257049 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) / q11EdgeS001G036082P01LogDown)) = N3.frac (990453429184779509089173257431265211960553088475727347239095757490901451104906449006288304927484667690001962234652096055546603331674241748531722261347452890391) (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G036082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((990453429184779509089173257431265211960553088475727347239095757490901451104906449006288304927484667690001962234652096055546603331674241748531722261347452890391 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000) * (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Int) = (52100247567667842261419363004999187151463314019663023788433268475407246112914374195230874073299315922365064185157758068962685664629751392862894610927783662628119 : Int) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) / q11EdgeS001G036082P01LogDown)) + ((q11EdgeS001G036082P01LogK : Rat) * L2.hi)) = N3.frac (52100247567667842261419363004999187151463314019663023788433268475407246112914374195230874073299315922365064185157758068962685664629751392862894610927783662628119) (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553785050154 : Int) * 184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 ≤ (260501237838175999500620678612227322008127102964812933485237942657922316385240549372863087288099145139954865445883725646911562732218306277312950352762240506306189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94251176155952338527281460005362578665596177894181986133343453369898101137543754635459362887692390309694702247664739865617575705002397241724476997520260453105664 rfl
  have hInt114 : (260501237838175999500620678612227322008127102964812933485237942657922316385240549372863087288099145139954865445883725646911562732218306277312950352762240506306189 : Int) * 1099511627776 < ((1553785050154 : Int)+1) * 184339616361113311258810092934586914545332633148515492837909606168059147710065369655725274473522262885651868362920977257906835780942812938240000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90088440205160972731528632929224335879736455254333506704566152798161046572521615020265911585829872575957166115256237392289260075940415696515523002479739546894335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogK : Rat) * L2.lo))) = N3.frac (1553785050154) 1099511627776 := root129_rdn_cert (1553785050154 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553785050156 : Int)-1) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 < (52100247567667842261419363004999187151463314019663023788433268475407246112914374195230874073299315922365064185157758068962685664629751392862894610927783662628119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17872967761135454594223060257020174542260836029289121108230961377837508936726232316020297208549903107399955564283538079762943438880258966905612480222339839033343 rfl
  have hInt118 : (52100247567667842261419363004999187151463314019663023788433268475407246112914374195230874073299315922365064185157758068962685664629751392862894610927783662628119 : Int) * 1099511627776 ≤ (1553785050156 : Int) * 36867923272222662251762018586917382909066526629703098567581921233611829542013073931145054894704452577130373672584195451581367156188562587648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18994955511087207657538958329897208366805690600413977459350959855774320605286841615124757686154549469730418108300657371818423717308303620742387519777660160966656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) / q11EdgeS001G036082P01LogDown)) + ((q11EdgeS001G036082P01LogK : Rat) * L2.hi))) = N3.frac (1553785050156) 1099511627776 := root129_rup_cert (1553785050156 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G036082P01LogPositive.lo = N3.frac (776892525077) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G036082P01LogPositive.hi = N3.frac (388446262539) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553785050154 : Int) * 549755813888 = (776892525077 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogK : Rat) * L2.lo))) = q11EdgeS001G036082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553785050156 : Int) * 274877906944 = (388446262539 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P01LogY * q11EdgeS001G036082P01LogP6) / ((1 : Rat) - (q11EdgeS001G036082P01LogY ^ 2))))) + ((q11EdgeS001G036082P01LogUp - q11EdgeS001G036082P01LogDown) / q11EdgeS001G036082P01LogDown)) + ((q11EdgeS001G036082P01LogK : Rat) * L2.hi))) = q11EdgeS001G036082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G036082P01LogValue : QI := ⟨((776892525077 : Rat) / 549755813888), ((388446262539 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082P01LogValue_exact : logI q11EdgeS001G036082P01LogArgument = q11EdgeS001G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P01LogArgument q11EdgeS001G036082P01LogK q11EdgeS001G036082P01LogPositive q11EdgeS001G036082P01LogValue q11EdgeS001G036082P01LogK_exact q11EdgeS001G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01LogArgument = N3.frac (394565758328771629025217018439166997809) (96026725501411492025461870033506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96026725501411492025461870033506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96026725501411492025461870033506249999 rfl
  have hInt7 : (0 : Int) * 96026725501411492025461870033506250000 < (394565758328771629025217018439166997809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394565758328771629025217018439166997808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P01LogPositive.lo = N3.frac (776892525077) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G036082P01LogPositive.hi = N3.frac (388446262539) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G036082P01LogValue.lo = N3.frac (776892525077) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G036082P01LogValue.hi = N3.frac (388446262539) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (776892525077 : Int) * 549755813888 = (776892525077 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G036082P01LogPositive.lo = q11EdgeS001G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (388446262539 : Int) * 274877906944 = (388446262539 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G036082P01LogPositive.hi = q11EdgeS001G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P01AtanMagnitude : Rat := ((19820192589672551303 : Rat) / 1313668160937500000)
def q11EdgeS001G036082P01AtanReduced : Rat := ((1313668160937500000 : Rat) / 19820192589672551303)
def q11EdgeS001G036082P01AtanRatio : Rat := ((1313668160937500000 : Rat) / 19820192589672551303)
def q11EdgeS001G036082P01AtanDown : Rat := ((72874842737 : Rat) / 1099511627776)
def q11EdgeS001G036082P01AtanUp : Rat := ((36437421369 : Rat) / 549755813888)
def q11EdgeS001G036082P01AtanIndex : Nat := 0
theorem q11EdgeS001G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P01AtanArgument = q11EdgeS001G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P01AtanArgument = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt5 : (0 : Int) * 1313668160937500000 ≤ (19820192589672551303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19820192589672551303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P01AtanMagnitude = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hInt8 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19820192589672551303 : Int) * 1313668160937500000 = (19820192589672551303 : Int) * 1313668160937500000 := rfl
  have hBridge11 : q11EdgeS001G036082P01AtanArgument = q11EdgeS001G036082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P01AtanMagnitude = q11EdgeS001G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P01AtanMagnitude = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt5 : (1 : Int) * 1313668160937500000 < (19820192589672551303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18506524428735051302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1313668160937500000 * (19820192589672551303 : Int) = (1313668160937500000 : Int) * 1 * (19820192589672551303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P01AtanMagnitude) = N3.frac (1313668160937500000) (19820192589672551303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P01AtanReduced = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hInt14 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1313668160937500000 : Int) * 19820192589672551303 = (1313668160937500000 : Int) * 19820192589672551303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P01AtanMagnitude) = q11EdgeS001G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P01AtanIndex_exact : atIdx q11EdgeS001G036082P01AtanReduced = q11EdgeS001G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P01AtanReduced = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19820192589672551303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19820192589672551302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1313668160937500000 : Int) * 8 < (1 : Int) * 19820192589672551303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310847302172551302 rfl
  have hBridge13 : q11EdgeS001G036082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P01AtanIndex]
theorem q11EdgeS001G036082P01AtanRatio_exact : (q11EdgeS001G036082P01AtanReduced - (q11EdgeS001G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P01AtanReduced * ((q11EdgeS001G036082P01AtanIndex : Rat) / 4)) = q11EdgeS001G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P01AtanReduced = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1313668160937500000 : Int) * 1 - (0 : Int) * 19820192589672551303) * (19820192589672551303 : Int) = (1313668160937500000 : Int) * 19820192589672551303 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P01AtanReduced - ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1313668160937500000) (19820192589672551303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1313668160937500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19820192589672551303 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P01AtanReduced * ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P01AtanReduced * ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1313668160937500000 : Int) * 1 * (19820192589672551303 : Int) = (1313668160937500000 : Int) * 19820192589672551303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P01AtanReduced - ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P01AtanReduced * ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1313668160937500000) (19820192589672551303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P01AtanRatio = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hInt35 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19820192589672551303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1313668160937500000 : Int) * 19820192589672551303 = (1313668160937500000 : Int) * 19820192589672551303 := rfl
  have hBridge38 : ((q11EdgeS001G036082P01AtanReduced - ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P01AtanReduced * ((q11EdgeS001G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P01AtanDown_exact : rdn q11EdgeS001G036082P01AtanRatio = q11EdgeS001G036082P01AtanDown := by
  have hBridge1 : q11EdgeS001G036082P01AtanRatio = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hInt2 : 0 < (19820192589672551303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72874842737 : Int) * 19820192589672551303 ≤ (1313668160937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455016668310563689 rfl
  have hInt4 : (1313668160937500000 : Int) * 1099511627776 < ((72874842737 : Int)+1) * 19820192589672551303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19365175921361987613 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P01AtanRatio) = N3.frac (72874842737) 1099511627776 := root129_rdn_cert (72874842737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72874842737 : Int) * 1099511627776 = (72874842737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P01AtanRatio) = q11EdgeS001G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P01AtanUp_exact : rup q11EdgeS001G036082P01AtanRatio = q11EdgeS001G036082P01AtanUp := by
  have hBridge1 : q11EdgeS001G036082P01AtanRatio = N3.frac (1313668160937500000) (19820192589672551303) := rfl
  have hInt2 : 0 < (19820192589672551303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72874842738 : Int)-1) * 19820192589672551303 < (1313668160937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455016668310563688 rfl
  have hInt4 : (1313668160937500000 : Int) * 1099511627776 ≤ (72874842738 : Int) * 19820192589672551303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19365175921361987614 rfl
  have hBridge5 : (rup q11EdgeS001G036082P01AtanRatio) = N3.frac (72874842738) 1099511627776 := root129_rup_cert (72874842738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P01AtanUp = N3.frac (36437421369) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72874842738 : Int) * 549755813888 = (36437421369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P01AtanRatio) = q11EdgeS001G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P01AtanH0 : Rat := ((8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G036082P01AtanH1 : Rat := ((2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G036082P01AtanH2 : Rat := ((1220596074590395548651416714992481832223539071749853866853334899702412471013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G036082P01AtanH3 : Rat := ((144196076310845932139701591611064530184775615127679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G036082P01AtanH4 : Rat := ((13250387331425438586907415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P01AtanP1 : Rat := ((5310742703942481651169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P01AtanP2 : Rat := ((28203988067478301313202588002404244599066561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P01AtanP3 : Rat := ((149784123851441201553313684606230164620629881233596785807414459809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P01AtanP4 : Rat := ((795464942910458405549221215292864684148582008161186705616840971011876728650512508366721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P01AtanP5 : Rat := ((4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P01AtanP6 : Rat := ((22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P01AtanH6_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 6 0 = q11EdgeS001G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P01AtanH5_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 5 1 = q11EdgeS001G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5310742703942481651169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH6)) = q11EdgeS001G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 5 0 q11EdgeS001G036082P01AtanH6 q11EdgeS001G036082P01AtanH5 q11EdgeS001G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec15447b4fe1a45b : q11EdgeS001G036082P01AtanH4 = N3.frac (13250387331425438586907415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanH4_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 4 2 = q11EdgeS001G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH4 = N3.frac (13250387331425438586907415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec15447b4fe1a45b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5310742703942481651169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5310742703942481651169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH5) = N3.frac (-5310742703942481651169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5310742703942481651169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250387331425438586907415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH5)) = N3.frac (13250387331425438586907415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250387331425438586907415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250387331425438586907415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH5)) = q11EdgeS001G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 4 1 q11EdgeS001G036082P01AtanH5 q11EdgeS001G036082P01AtanH4 q11EdgeS001G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e211a775a594eb98 : q11EdgeS001G036082P01AtanH3 = N3.frac (144196076310845932139701591611064530184775615127679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanH3_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 3 3 = q11EdgeS001G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH3 = N3.frac (144196076310845932139701591611064530184775615127679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e211a775a594eb98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH4 = N3.frac (13250387331425438586907415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec15447b4fe1a45b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5310742703942481651169 : Int) * (13250387331425438586907415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-70369397844779537494743832549641251594529518135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH4) = N3.frac (-70369397844779537494743832549641251594529518135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-70369397844779537494743832549641251594529518135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144196076310845932139701591611064530184775615127679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH4)) = N3.frac (144196076310845932139701591611064530184775615127679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144196076310845932139701591611064530184775615127679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144196076310845932139701591611064530184775615127679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH4)) = q11EdgeS001G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 3 2 q11EdgeS001G036082P01AtanH4 q11EdgeS001G036082P01AtanH3 q11EdgeS001G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_748199843d1f3079 : q11EdgeS001G036082P01AtanH2 = N3.frac (1220596074590395548651416714992481832223539071749853866853334899702412471013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanH2_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 2 4 = q11EdgeS001G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH2 = N3.frac (1220596074590395548651416714992481832223539071749853866853334899702412471013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_748199843d1f3079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH3 = N3.frac (144196076310845932139701591611064530184775615127679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e211a775a594eb98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5310742703942481651169 : Int) * (144196076310845932139701591611064530184775615127679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-765788260204958349961690604472139848981453756990014224987639558674606751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH3) = N3.frac (-765788260204958349961690604472139848981453756990014224987639558674606751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-765788260204958349961690604472139848981453756990014224987639558674606751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220596074590395548651416714992481832223539071749853866853334899702412471013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH3)) = N3.frac (1220596074590395548651416714992481832223539071749853866853334899702412471013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220596074590395548651416714992481832223539071749853866853334899702412471013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220596074590395548651416714992481832223539071749853866853334899702412471013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH3)) = q11EdgeS001G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 2 3 q11EdgeS001G036082P01AtanH3 q11EdgeS001G036082P01AtanH2 q11EdgeS001G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47fd128a02d5ea5b : q11EdgeS001G036082P01AtanH1 = N3.frac (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanH1_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 1 5 = q11EdgeS001G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH1 = N3.frac (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47fd128a02d5ea5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH2 = N3.frac (1220596074590395548651416714992481832223539071749853866853334899702412471013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_748199843d1f3079
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5310742703942481651169 : Int) * (1220596074590395548651416714992481832223539071749853866853334899702412471013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6482271697591776277674548691800368487098430544786205399759269724376214456554151480552029590064197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH2) = N3.frac (-6482271697591776277674548691800368487098430544786205399759269724376214456554151480552029590064197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6482271697591776277674548691800368487098430544786205399759269724376214456554151480552029590064197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH2)) = N3.frac (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH2)) = q11EdgeS001G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 1 4 q11EdgeS001G036082P01AtanH2 q11EdgeS001G036082P01AtanH1 q11EdgeS001G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_026e330eac456743 : q11EdgeS001G036082P01AtanH0 = N3.frac (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanH0_exact : hsum (-q11EdgeS001G036082P01AtanDown ^ 2) 0 6 = q11EdgeS001G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge8 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (-5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P01AtanH0 = N3.frac (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_026e330eac456743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P01AtanH1 = N3.frac (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47fd128a02d5ea5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5310742703942481651169 : Int) * (2460582754791059368888575521934032323879025292777147743889073787310287568820085683795969180821681083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13067521912453310930538231952764390337699408989272397930954731312597521095585156512255977744217713816982841664260172136027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH1) = N3.frac (-13067521912453310930538231952764390337699408989272397930954731312597521095585156512255977744217713816982841664260172136027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13067521912453310930538231952764390337699408989272397930954731312597521095585156512255977744217713816982841664260172136027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH1)) = N3.frac (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P01AtanDown ^ 2)) * q11EdgeS001G036082P01AtanH1)) = q11EdgeS001G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P01AtanDown ^ 2) 0 5 q11EdgeS001G036082P01AtanH1 q11EdgeS001G036082P01AtanH0 q11EdgeS001G036082P01AtanH1_exact hBridge33
theorem q11EdgeS001G036082P01AtanP0_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4f0ebcff886c832 : q11EdgeS001G036082P01AtanP1 = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP1_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP1 = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4f0ebcff886c832
  have hBridge2 : q11EdgeS001G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP0 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5310742703942481651169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5310742703942481651169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP0 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 0 q11EdgeS001G036082P01AtanP0 q11EdgeS001G036082P01AtanP1 q11EdgeS001G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6eba5de8acc9aae1 : q11EdgeS001G036082P01AtanP2 = N3.frac (28203988067478301313202588002404244599066561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP2_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP2 = N3.frac (28203988067478301313202588002404244599066561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6eba5de8acc9aae1
  have hBridge2 : q11EdgeS001G036082P01AtanP1 = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4f0ebcff886c832
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5310742703942481651169 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28203988067478301313202588002404244599066561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP1 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (28203988067478301313202588002404244599066561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28203988067478301313202588002404244599066561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28203988067478301313202588002404244599066561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP1 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 1 q11EdgeS001G036082P01AtanP1 q11EdgeS001G036082P01AtanP2 q11EdgeS001G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_deb0561129f616e0 : q11EdgeS001G036082P01AtanP3 = N3.frac (149784123851441201553313684606230164620629881233596785807414459809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP3_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP3 = N3.frac (149784123851441201553313684606230164620629881233596785807414459809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deb0561129f616e0
  have hBridge2 : q11EdgeS001G036082P01AtanP2 = N3.frac (28203988067478301313202588002404244599066561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6eba5de8acc9aae1
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28203988067478301313202588002404244599066561 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (149784123851441201553313684606230164620629881233596785807414459809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP2 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (149784123851441201553313684606230164620629881233596785807414459809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149784123851441201553313684606230164620629881233596785807414459809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (149784123851441201553313684606230164620629881233596785807414459809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP2 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 2 q11EdgeS001G036082P01AtanP2 q11EdgeS001G036082P01AtanP3 q11EdgeS001G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9ebdcfa98964a06 : q11EdgeS001G036082P01AtanP4 = N3.frac (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP4_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP4 = N3.frac (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9ebdcfa98964a06
  have hBridge2 : q11EdgeS001G036082P01AtanP3 = N3.frac (149784123851441201553313684606230164620629881233596785807414459809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_deb0561129f616e0
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149784123851441201553313684606230164620629881233596785807414459809 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP3 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP3 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 3 q11EdgeS001G036082P01AtanP3 q11EdgeS001G036082P01AtanP4 q11EdgeS001G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49e1ecea4637006d : q11EdgeS001G036082P01AtanP5 = N3.frac (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP5_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP5 = N3.frac (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49e1ecea4637006d
  have hBridge2 : q11EdgeS001G036082P01AtanP4 = N3.frac (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9ebdcfa98964a06
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795464942910458405549221215292864684148582008161186705616840971011876728650512508366721 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP4 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP4 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 4 q11EdgeS001G036082P01AtanP4 q11EdgeS001G036082P01AtanP5 q11EdgeS001G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a3a5d6068267219 : q11EdgeS001G036082P01AtanP6 = N3.frac (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanP6_exact : (q11EdgeS001G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P01AtanP6 = N3.frac (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8a3a5d6068267219
  have hBridge2 : q11EdgeS001G036082P01AtanP5 = N3.frac (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49e1ecea4637006d
  have hBridge3 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72874842737 : Int) * (72874842737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5310742703942481651169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P01AtanDown ^ 2) = (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanDown) := pow_two q11EdgeS001G036082P01AtanDown
  have hBridge10 : (q11EdgeS001G036082P01AtanDown ^ 2) = N3.frac (5310742703942481651169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4224509641803739672496844435030098172599745609059551976657008380521010668029183184946811196810418135450346849 : Int) * (5310742703942481651169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P01AtanP5 * (q11EdgeS001G036082P01AtanDown ^ 2)) = N3.frac (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P01AtanP5 * (q11EdgeS001G036082P01AtanDown ^ 2)) = q11EdgeS001G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P01AtanDown ^ 2) 5 q11EdgeS001G036082P01AtanP5 q11EdgeS001G036082P01AtanP6 q11EdgeS001G036082P01AtanP5_exact hBridge19
def q11EdgeS001G036082P01AtanSeries : QI := ⟨((10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Rat) / (45045 * 2 ^ 520)), ((10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082P01AtanShifted : QI := ⟨((10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Rat) / (45045 * 2 ^ 520)), ((10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082P01AtanPositive : QI := ⟨((4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G036082P01AtanValue : QI := ⟨((1654340414739 : Rat) / 1099511627776), ((1654340414741 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b6ffc3eb7916530e : q11EdgeS001G036082P01AtanSeries.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ff886813497e155 : q11EdgeS001G036082P01AtanSeries.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanSeries_exact : atser q11EdgeS001G036082P01AtanRatio = q11EdgeS001G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P01AtanRatio q11EdgeS001G036082P01AtanDown q11EdgeS001G036082P01AtanUp q11EdgeS001G036082P01AtanH0 q11EdgeS001G036082P01AtanP6 q11EdgeS001G036082P01AtanSeries
    q11EdgeS001G036082P01AtanDown_exact q11EdgeS001G036082P01AtanUp_exact q11EdgeS001G036082P01AtanH0_exact q11EdgeS001G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01AtanDown = N3.frac (72874842737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P01AtanUp = N3.frac (36437421369) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P01AtanH0 = N3.frac (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_026e330eac456743
  have hBridge7 : q11EdgeS001G036082P01AtanP6 = N3.frac (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8a3a5d6068267219
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72874842737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72874842737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (72874842737 : Int) * (8934428305658684952227221699037671754214731163163987074027279939100746489192769582879465171371459872108421649221309892411813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (651095057719878033091787139207804273327025450444308645361638802809841837599227953429818111990363892790007360300289136918653262016052181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) = N3.frac (651095057719878033091787139207804273327025450444308645361638802809841837599227953429818111990363892790007360300289136918653262016052181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72874842737 : Int) * (22435283757943877046410775687836108695577029402893284147456237702872879746670452781407385293806665909432975057706338038659276316481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) = N3.frac (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat)) = N3.frac (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((651095057719878033091787139207804273327025450444308645361638802809841837599227953429818111990363892790007360300289136918653262016052181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) - ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat))) = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((651095057719878033091787139207804273327025450444308645361638802809841837599227953429818111990363892790007360300289136918653262016052181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1634967775620130414229249328553239425020214225205473095039328441186551244640921645809647440816527318232227142172392884495455787889781516248497 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10232633141913497607487417436902339615428027890549907928875222410766512571269914069236820405876075431011541564830976266599589476506174574876383110275843867650233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) + ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat))) = N3.frac (10232633141913497607487417436902339615428027890549907928875222410766512571269914069236820405876075431011541564830976266599589476506174574876383110275843867650233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36437421369 : Int) * 1099511627776 - (72874842737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P01AtanUp - q11EdgeS001G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10232633141913497607487417436902339615428027890549907928875222410766512571269914069236820405876075431011541564830976266599589476506174574876383110275843867650233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) + ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P01AtanUp - q11EdgeS001G036082P01AtanDown)) = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P01AtanSeries.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ffc3eb7916530e
  have hBridge52 : q11EdgeS001G036082P01AtanSeries.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ff886813497e155
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) - ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat))) = q11EdgeS001G036082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanH0) + ((q11EdgeS001G036082P01AtanDown * q11EdgeS001G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P01AtanUp - q11EdgeS001G036082P01AtanDown)) = q11EdgeS001G036082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5987d094cade2d43 : q11EdgeS001G036082P01AtanShifted.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1e3142884253be7 : q11EdgeS001G036082P01AtanShifted.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanShifted_exact : atanS q11EdgeS001G036082P01AtanReduced = q11EdgeS001G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P01AtanReduced q11EdgeS001G036082P01AtanRatio q11EdgeS001G036082P01AtanIndex q11EdgeS001G036082P01AtanSeries q11EdgeS001G036082P01AtanShifted
    q11EdgeS001G036082P01AtanIndex_exact q11EdgeS001G036082P01AtanRatio_exact q11EdgeS001G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01AtanSeries.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ffc3eb7916530e
  have hBridge5 : q11EdgeS001G036082P01AtanSeries.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ff886813497e155
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P01AtanSeries.lo) = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P01AtanSeries.hi) = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P01AtanShifted.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5987d094cade2d43
  have hBridge17 : q11EdgeS001G036082P01AtanShifted.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1e3142884253be7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P01AtanSeries.lo) = q11EdgeS001G036082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P01AtanSeries.hi) = q11EdgeS001G036082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fccefa7b5f37b3c8 : q11EdgeS001G036082P01AtanPositive.lo = N3.frac (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b56ed6dec19577e : q11EdgeS001G036082P01AtanPositive.hi = N3.frac (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P01AtanPositive_exact : atanP q11EdgeS001G036082P01AtanMagnitude = q11EdgeS001G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P01AtanMagnitude q11EdgeS001G036082P01AtanReduced q11EdgeS001G036082P01AtanShifted q11EdgeS001G036082P01AtanPositive
    q11EdgeS001G036082P01AtanReduced_exact q11EdgeS001G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01AtanMagnitude = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt7 : (1 : Int) * 1313668160937500000 < (19820192589672551303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18506524428735051302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P01AtanShifted.lo = N3.frac (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5987d094cade2d43
  have hBridge24 : q11EdgeS001G036082P01AtanShifted.hi = N3.frac (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1e3142884253be7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10232633142054116770936401306964923662644061066792353532211566036256963296516238939211956748234394619424036560671870670711953237834500028940856651087465708628153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P01AtanShifted.hi) = N3.frac (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10232633141913486277160732389398569006730181016600692538790641736837963948723816646436695044289069970154776706296660917265494221823485021367773034089936265566023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P01AtanShifted.lo) = N3.frac (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P01AtanPositive.lo = N3.frac (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fccefa7b5f37b3c8
  have hBridge46 : q11EdgeS001G036082P01AtanPositive.hi = N3.frac (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b56ed6dec19577e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P01AtanShifted.hi) = q11EdgeS001G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P01AtanShifted.lo) = q11EdgeS001G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P01AtanValue_exact : atanI q11EdgeS001G036082P01AtanArgument = q11EdgeS001G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P01AtanArgument q11EdgeS001G036082P01AtanMagnitude q11EdgeS001G036082P01AtanPositive q11EdgeS001G036082P01AtanValue
    q11EdgeS001G036082P01AtanMagnitude_exact q11EdgeS001G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01AtanArgument = N3.frac (19820192589672551303) (1313668160937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt7 : (0 : Int) * 1313668160937500000 ≤ (19820192589672551303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19820192589672551303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P01AtanPositive.lo = N3.frac (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fccefa7b5f37b3c8
  have hBridge10 : q11EdgeS001G036082P01AtanPositive.hi = N3.frac (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b56ed6dec19577e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654340414739 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2613434123086738855160158529044974238510647832418583270921872058880790920156930871663195505055682335368708232212342585643806455073429988722870038266232059840112748749737951232 rfl
  have hInt13 : (4437102607356411428785266002890795838567510764240693754032627608746980643351507916672616179540999911790864941297595546579953229150095756297972408236980738221623142851458499307 : Int) * 1099511627776 < ((1654340414739 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335563475566895355534724068827009837721324986861613797923625134637016017024040434831142521120724719808525581518176282328397371348758161878873632239036778559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P01AtanPositive.lo) = N3.frac (1654340414739) 1099511627776 := root129_rdn_cert (1654340414739 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654340414741 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2613671753471706612602296409860100478771301596508009101340694846620606725822233800400085957004238717862254359904762894685879977936309681214734291886594844345878453218101428223 rfl
  have hInt17 : (4437102607359093742600358679894042392798053507044805509157686328041650506636722461141930634300324809393688420032741073552129586359827585859182831074641480668779543393926249749 : Int) * 1099511627776 ≤ (1654340414741 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335325845181927598092586188011883597460671222772187967504802346897200211358737506094252069172168337314979453825755973286323848485878469387009378618673994054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G036082P01AtanPositive.hi) = N3.frac (1654340414741) 1099511627776 := root129_rup_cert (1654340414741 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P01AtanValue.lo = N3.frac (1654340414739) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P01AtanValue.hi = N3.frac (1654340414741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654340414739 : Int) * 1099511627776 = (1654340414739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P01AtanPositive.lo) = q11EdgeS001G036082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654340414741 : Int) * 1099511627776 = (1654340414741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P01AtanPositive.hi) = q11EdgeS001G036082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P01 : EV := ⟨⟨((-215378069737 : Rat) / 549755813888), ((-430756139471 : Rat) / 1099511627776)⟩, ⟨((776892525077 : Rat) / 1099511627776), ((388446262539 : Rat) / 549755813888)⟩, ⟨((1654340414739 : Rat) / 1099511627776), ((1654340414741 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P01AtU_exact : edge q11EdgeS001G036082P01U q11EdgeS001G036082Y = q11EdgeS001G036082P01 := by
  refine q11Edge082_exact q11EdgeS001G036082P01U q11EdgeS001G036082Y q11EdgeS001G036082P01LogArgument q11EdgeS001G036082P01AtanArgument q11EdgeS001G036082P01LogValue q11EdgeS001G036082P01AtanValue q11EdgeS001G036082P01
    q11EdgeS001G036082P01LogArgument_exact q11EdgeS001G036082P01AtanArgument_exact q11EdgeS001G036082P01LogValue_exact q11EdgeS001G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P01U = N3.frac (19820192589672551303) (9799322706259422500) := rfl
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
  have hInt17 : 0 < (9799322706259422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9799322706259422499 rfl
  have hInt18 : (0 : Int) * 9799322706259422500 ≤ (19820192589672551303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19820192589672551303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P01LogValue.lo = N3.frac (776892525077) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G036082P01LogValue.hi = N3.frac (388446262539) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (776892525077 : Int) * (1099511627776 : Int) = (776892525077 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) = N3.frac (776892525077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (388446262539 : Int) * (549755813888 : Int) = (388446262539 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) = N3.frac (388446262539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P01AtanValue.lo = N3.frac (1654340414739) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P01AtanValue.hi = N3.frac (1654340414741) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((776892525077 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322619102699 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-322619102699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19820192589672551303 : Int) * (-322619102699 : Int) * (10774469259861615137112719360000 : Int) = (-6394372748601527595603903266797 : Int) * 9799322706259422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (-6394372748601527595603903266797) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1654340414739 : Int) * (538723462993080756855635968 : Int) = (108662716509738157452890625 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.lo) = N3.frac (108662716509738157452890625) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6394372748601527595603903266797 : Int) * 538723462993080756855635968 + (108662716509738157452890625 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-4221118418406764446546090766797 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.lo)) = N3.frac (-4221118418406764446546090766797) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((388446262539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161309551349 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-161309551349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19820192589672551303 : Int) * (-161309551349 : Int) * (5387234629930807568556359680000 : Int) = (-3197186374290853701507115357747 : Int) * 9799322706259422500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3197186374290853701507115357747) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1654340414741 : Int) * (538723462993080756855635968 : Int) = (108662716509869524268984375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.hi) = N3.frac (108662716509869524268984375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3197186374290853701507115357747 : Int) * 538723462993080756855635968 + (108662716509869524268984375 : Int) * 5387234629930807568556359680000) * (5387234629930807568556359680000 : Int) = (-2110559209192158458817271607747 : Int) * 5387234629930807568556359680000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.hi)) = N3.frac (-2110559209192158458817271607747) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-430756139474 : Int) * 10774469259861615137112719360000 ≤ (-4221118418406764446546090766797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599222829740174285166532886528 rfl
  have hInt80 : (-4221118418406764446546090766797 : Int) * 1099511627776 < ((-430756139474 : Int)+1) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9175246430121440851946186473471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.lo))) = N3.frac (-430756139474) 1099511627776 := root129_rdn_cert (-430756139474 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5387234629930807568556359680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-430756139471 : Int)-1) * 5387234629930807568556359680000 < (-2110559209192158458817271607747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2365801681550706833664746979327 rfl
  have hInt84 : (-2110559209192158458817271607747 : Int) * 1099511627776 ≤ (-430756139471 : Int) * 5387234629930807568556359680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021432948380100734891612700672 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.hi))) = N3.frac (-430756139471) 1099511627776 := root129_rup_cert (-430756139471 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P01.g.lo = N3.frac (-215378069737) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-430756139474 : Int) * 549755813888 = (-215378069737 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.lo))) = q11EdgeS001G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P01.g.hi = N3.frac (-430756139471) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-430756139471 : Int) * 1099511627776 = (-430756139471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P01AtanValue.hi))) = q11EdgeS001G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P01.l.lo = N3.frac (776892525077) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776892525077 : Int) * 1099511627776 = (776892525077 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.lo) = q11EdgeS001G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P01.l.hi = N3.frac (388446262539) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (388446262539 : Int) * 549755813888 = (388446262539 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P01LogValue.hi) = q11EdgeS001G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P01.a.lo = N3.frac (1654340414739) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654340414739 : Int) * 1099511627776 = (1654340414739 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P01AtanValue.lo = q11EdgeS001G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P01.a.hi = N3.frac (1654340414741) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654340414741 : Int) * 1099511627776 = (1654340414741 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P01AtanValue.hi = q11EdgeS001G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P01_exact : edge (q11EdgeS001G036082X - pinnedEdge 1) q11EdgeS001G036082Y = q11EdgeS001G036082P01 := by
  rw [q11EdgeS001G036082P01U_exact]
  exact q11EdgeS001G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
