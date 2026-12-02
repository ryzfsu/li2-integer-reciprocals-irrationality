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
def q11EdgeS001G036082P02U : Rat := ((37190554502780246981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082P02LogArgument : Rat := ((1390040240372511757351927327275359614361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082P02AtanArgument : Rat := ((37190554502780246981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082P02U_exact : q11EdgeS001G036082X - pinnedEdge 2 = q11EdgeS001G036082P02U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (16 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (37190554502780246981 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 2) = N3.frac (37190554502780246981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P02U = N3.frac (37190554502780246981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37190554502780246981 : Int) * 19598645412518845000 = (37190554502780246981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 2) = q11EdgeS001G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P02LogArgument_exact : q11EdgeS001G036082P02U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P02LogArgument := by
  have hBridge1 : q11EdgeS001G036082P02U = N3.frac (37190554502780246981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37190554502780246981 : Int) * (37190554502780246981 : Int) * (384106902005645968101847480134025000000 : Int) = (1383137344224268103748411702275359614361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082P02U * q11EdgeS001G036082P02U) = N3.frac (1383137344224268103748411702275359614361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02U ^ 2) = (q11EdgeS001G036082P02U * q11EdgeS001G036082P02U) := pow_two q11EdgeS001G036082P02U
  have hBridge8 : (q11EdgeS001G036082P02U ^ 2) = N3.frac (1383137344224268103748411702275359614361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1383137344224268103748411702275359614361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P02U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P02LogArgument = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 = (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P02U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P02AtanArgument_exact : q11EdgeS001G036082P02U / q11EdgeS001G036082Y = q11EdgeS001G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P02U = N3.frac (37190554502780246981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37190554502780246981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (37190554502780246981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P02U / q11EdgeS001G036082Y) = N3.frac (37190554502780246981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P02AtanArgument = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37190554502780246981 : Int) * 2627336321875000000 = (37190554502780246981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082P02U / q11EdgeS001G036082Y) = q11EdgeS001G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P02LogK : Int := 2
def q11EdgeS001G036082P02LogDown : Rat := ((994752632265 : Rat) / 1099511627776)
def q11EdgeS001G036082P02LogUp : Rat := ((497376316133 : Rat) / 549755813888)
def q11EdgeS001G036082P02LogY : Rat := ((-104758995511 : Rat) / 2094264260041)
theorem q11EdgeS001G036082P02LogK_exact : logRed q11EdgeS001G036082P02LogArgument = q11EdgeS001G036082P02LogK := by
  have hBridge1 : q11EdgeS001G036082P02LogArgument = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (134701214882910179017558265051299299241 : Int) * 1390040240372511757351927327275359614361 + (-487468744083014656252497541004112892132 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P02LogArgument.num = (1390040240372511757351927327275359614361 : Int) ∧ q11EdgeS001G036082P02LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (134701214882910179017558265051299299241) (-487468744083014656252497541004112892132) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1390040240372511757351927327275359614361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1390040240372511757351927327275359614361 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1390040240372511757351927327275359614361 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1390040240372511757351927327275359614361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P02LogArgument / pow2z (2 : Int)) = N3.frac (1390040240372511757351927327275359614361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1536427608022583872407389920536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536427608022583872407389920536099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1390040240372511757351927327275359614361 : Int) * 3 ≤ (4 : Int) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1975589710972800217573777700318321156917 rfl
  have hBridge42 : (q11EdgeS001G036082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1536427608022583872407389920536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536427608022583872407389920536099999999 rfl
  have hInt45 : (2 : Int) * 1536427608022583872407389920536100000000 ≤ (1390040240372511757351927327275359614361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097265505072367527241002140753878843083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1390040240372511757351927327275359614361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G036082P02LogDown_exact : rdn (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK) = q11EdgeS001G036082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogArgument = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1390040240372511757351927327275359614361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK) = N3.frac (1390040240372511757351927327275359614361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994752632265 : Int) * 1536427608022583872407389920536100000000 ≤ (1390040240372511757351927327275359614361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1039776287727925011873077604568236091136 rfl
  have hInt18 : (1390040240372511757351927327275359614361 : Int) * 1099511627776 < ((994752632265 : Int)+1) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496651320294658860534312315967863908863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK)) = N3.frac (994752632265) 1099511627776 := root129_rdn_cert (994752632265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P02LogDown = N3.frac (994752632265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994752632265 : Int) * 1099511627776 = (994752632265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK)) = q11EdgeS001G036082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P02LogUp_exact : rup (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK) = q11EdgeS001G036082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogArgument = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1390040240372511757351927327275359614361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1390040240372511757351927327275359614361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK) = N3.frac (1390040240372511757351927327275359614361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994752632266 : Int)-1) * 1536427608022583872407389920536100000000 < (1390040240372511757351927327275359614361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039776287727925011873077604568236091135 rfl
  have hInt18 : (1390040240372511757351927327275359614361 : Int) * 1099511627776 ≤ (994752632266 : Int) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496651320294658860534312315967863908864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK)) = N3.frac (994752632266) 1099511627776 := root129_rup_cert (994752632266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P02LogUp = N3.frac (497376316133) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994752632266 : Int) * 549755813888 = (497376316133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P02LogArgument / pow2z q11EdgeS001G036082P02LogK)) = q11EdgeS001G036082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P02LogY_exact : logCoordinate q11EdgeS001G036082P02LogDown = q11EdgeS001G036082P02LogY := by
  have hBridge1 : q11EdgeS001G036082P02LogDown = N3.frac (994752632265) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((994752632265 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104758995511 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P02LogDown - (1 : Rat)) = N3.frac (-104758995511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((994752632265 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2094264260041 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P02LogDown + (1 : Rat)) = N3.frac (2094264260041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104758995511 : Int) * 1099511627776 * (2094264260041 : Int) = (-104758995511 : Int) * 1099511627776 * (2094264260041 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P02LogDown - (1 : Rat)) / (q11EdgeS001G036082P02LogDown + (1 : Rat))) = N3.frac (-104758995511) (2094264260041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P02LogDown = ((q11EdgeS001G036082P02LogDown - (1 : Rat)) / (q11EdgeS001G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P02LogDown = N3.frac (-104758995511) (2094264260041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt23 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104758995511 : Int) * 2094264260041 = (-104758995511 : Int) * 2094264260041 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P02LogDown = q11EdgeS001G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P02LogH0 : Rat := ((5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348 : Rat) / 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465)
def q11EdgeS001G036082P02LogH1 : Rat := ((428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123 : Rat) / 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265)
def q11EdgeS001G036082P02LogH2 : Rat := ((58573226074916525638917594134357214994599645529047233221140174337763324461408 : Rat) / 292342614464160444181859224677779160319630110761664860043595655261498556595065)
def q11EdgeS001G036082P02LogH3 : Rat := ((1908126773845251417534222025420122446013033425067599 : Rat) / 13330890456287328981255270260525423086028006669372373)
def q11EdgeS001G036082P02LogH4 : Rat := ((48344140724000113425898580 : Rat) / 434208336297622649662846419)
def q11EdgeS001G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P02LogP1 : Rat := ((10974447140473718151121 : Rat) / 4385942790885077269321681)
def q11EdgeS001G036082P02LogP2 : Rat := ((120438490039051769217696301374581498593556641 : Rat) / 19236494164916780636731991717929903443041856665761)
def q11EdgeS001G036082P02LogP3 : Rat := ((1321745842612044075828191791210665068379018459629329853818111144561 : Rat) / 84370162904519608710493282735289800958046208012024490633072339180807664241)
def q11EdgeS001G036082P02LogP4 : Rat := ((14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881 : Rat) / 370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121)
def q11EdgeS001G036082P02LogP5 : Rat := ((159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601 : Rat) / 1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401)
def q11EdgeS001G036082P02LogP6 : Rat := ((1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721 : Rat) / 7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081)
theorem q11EdgeS001G036082P02LogH6_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 6 0 = q11EdgeS001G036082P02LogH6 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P02LogH5_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 5 1 = q11EdgeS001G036082P02LogH5 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4385942790885077269321681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH6)) = q11EdgeS001G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 5 0 q11EdgeS001G036082P02LogH6 q11EdgeS001G036082P02LogH5 q11EdgeS001G036082P02LogH6_exact hBridge32
theorem q11EdgeS001G036082P02LogH4_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 4 2 = q11EdgeS001G036082P02LogH4 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH4 = N3.frac (48344140724000113425898580) (434208336297622649662846419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48245370699735849962538491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (1 : Int) * (48245370699735849962538491 : Int) = (10974447140473718151121 : Int) * 4385942790885077269321681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH5) = N3.frac (10974447140473718151121) (48245370699735849962538491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48245370699735849962538491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434208336297622649662846419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48245370699735849962538491 + (10974447140473718151121 : Int) * 9) * (434208336297622649662846419 : Int) = (48344140724000113425898580 : Int) * 9 * 48245370699735849962538491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH5)) = N3.frac (48344140724000113425898580) (434208336297622649662846419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434208336297622649662846419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434208336297622649662846419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48344140724000113425898580 : Int) * 434208336297622649662846419 = (48344140724000113425898580 : Int) * 434208336297622649662846419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH5)) = q11EdgeS001G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 4 1 q11EdgeS001G036082P02LogH5 q11EdgeS001G036082P02LogH4 q11EdgeS001G036082P02LogH5_exact hBridge32
theorem q11EdgeS001G036082P02LogH3_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 3 3 = q11EdgeS001G036082P02LogH3 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH3 = N3.frac (1908126773845251417534222025420122446013033425067599) (13330890456287328981255270260525423086028006669372373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH4 = N3.frac (48344140724000113425898580) (434208336297622649662846419) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434208336297622649662846419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1904412922326761283036467180075060440861143809910339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (48344140724000113425898580 : Int) * (1904412922326761283036467180075060440861143809910339 : Int) = (530550216927162071107835049294572164555659308180 : Int) * 4385942790885077269321681 * 434208336297622649662846419 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH4) = N3.frac (530550216927162071107835049294572164555659308180) (1904412922326761283036467180075060440861143809910339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1904412922326761283036467180075060440861143809910339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13330890456287328981255270260525423086028006669372373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1904412922326761283036467180075060440861143809910339 + (530550216927162071107835049294572164555659308180 : Int) * 7) * (13330890456287328981255270260525423086028006669372373 : Int) = (1908126773845251417534222025420122446013033425067599 : Int) * 7 * 1904412922326761283036467180075060440861143809910339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH4)) = N3.frac (1908126773845251417534222025420122446013033425067599) (13330890456287328981255270260525423086028006669372373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13330890456287328981255270260525423086028006669372373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13330890456287328981255270260525423086028006669372373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1908126773845251417534222025420122446013033425067599 : Int) * 13330890456287328981255270260525423086028006669372373 = (1908126773845251417534222025420122446013033425067599 : Int) * 13330890456287328981255270260525423086028006669372373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH4)) = q11EdgeS001G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 3 2 q11EdgeS001G036082P02LogH4 q11EdgeS001G036082P02LogH3 q11EdgeS001G036082P02LogH4_exact hBridge32
theorem q11EdgeS001G036082P02LogH2_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 2 4 = q11EdgeS001G036082P02LogH2 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH2 = N3.frac (58573226074916525638917594134357214994599645529047233221140174337763324461408) (292342614464160444181859224677779160319630110761664860043595655261498556595065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH3 = N3.frac (1908126773845251417534222025420122446013033425067599) (13330890456287328981255270260525423086028006669372373) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13330890456287328981255270260525423086028006669372373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58468522892832088836371844935555832063926022152332972008719131052299711319013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (1908126773845251417534222025420122446013033425067599 : Int) * (58468522892832088836371844935555832063926022152332972008719131052299711319013 : Int) = (20940636416887360509149839760276586134724675342852242484208657092722628479 : Int) * 4385942790885077269321681 * 13330890456287328981255270260525423086028006669372373 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH3) = N3.frac (20940636416887360509149839760276586134724675342852242484208657092722628479) (58468522892832088836371844935555832063926022152332972008719131052299711319013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58468522892832088836371844935555832063926022152332972008719131052299711319013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292342614464160444181859224677779160319630110761664860043595655261498556595065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58468522892832088836371844935555832063926022152332972008719131052299711319013 + (20940636416887360509149839760276586134724675342852242484208657092722628479 : Int) * 5) * (292342614464160444181859224677779160319630110761664860043595655261498556595065 : Int) = (58573226074916525638917594134357214994599645529047233221140174337763324461408 : Int) * 5 * 58468522892832088836371844935555832063926022152332972008719131052299711319013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH3)) = N3.frac (58573226074916525638917594134357214994599645529047233221140174337763324461408) (292342614464160444181859224677779160319630110761664860043595655261498556595065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292342614464160444181859224677779160319630110761664860043595655261498556595065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292342614464160444181859224677779160319630110761664860043595655261498556595065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58573226074916525638917594134357214994599645529047233221140174337763324461408 : Int) * 292342614464160444181859224677779160319630110761664860043595655261498556595065 = (58573226074916525638917594134357214994599645529047233221140174337763324461408 : Int) * 292342614464160444181859224677779160319630110761664860043595655261498556595065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH3)) = q11EdgeS001G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 2 3 q11EdgeS001G036082P02LogH3 q11EdgeS001G036082P02LogH2 q11EdgeS001G036082P02LogH3_exact hBridge32
theorem q11EdgeS001G036082P02LogH1_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 1 5 = q11EdgeS001G036082P02LogH1 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH1 = N3.frac (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123) (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH2 = N3.frac (58573226074916525638917594134357214994599645529047233221140174337763324461408) (292342614464160444181859224677779160319630110761664860043595655261498556595065) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292342614464160444181859224677779160319630110761664860043595655261498556595065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (58573226074916525638917594134357214994599645529047233221140174337763324461408 : Int) * (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) = (642808773406188290898157668003554349772854369672274637628277003022367122851251918607460630876438368 : Int) * 4385942790885077269321681 * 292342614464160444181859224677779160319630110761664860043595655261498556595065 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH2) = N3.frac (642808773406188290898157668003554349772854369672274637628277003022367122851251918607460630876438368) (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 + (642808773406188290898157668003554349772854369672274637628277003022367122851251918607460630876438368 : Int) * 3) * (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) = (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123 : Int) * 3 * 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH2)) = N3.frac (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123) (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123 : Int) * 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 = (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123 : Int) * 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH2)) = q11EdgeS001G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 1 4 q11EdgeS001G036082P02LogH2 q11EdgeS001G036082P02LogH1 q11EdgeS001G036082P02LogH2_exact hBridge32
theorem q11EdgeS001G036082P02LogH0_exact : hsum (q11EdgeS001G036082P02LogY ^ 2) 0 6 = q11EdgeS001G036082P02LogH0 := by
  have hBridge1 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt2 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge6 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge8 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P02LogH0 = N3.frac (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348) (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P02LogH1 = N3.frac (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123) (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265) := rfl
  have hInt19 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10974447140473718151121 : Int) * (428042136232599527117205825717419580743528394775142096270444352919712745868294186461982856051390473123 : Int) * (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) = (4697525797980113584514762171229455412897280422741676367167628005804183281978089491423480927107097217712217999709061002820883 : Int) * 4385942790885077269321681 * 1282197982377580016478923004148248079181266621216409464898448227750071136236328803630126186261542104265 := rfl
  have hBridge23 : ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH1) = N3.frac (4697525797980113584514762171229455412897280422741676367167628005804183281978089491423480927107097217712217999709061002820883) (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 + (4697525797980113584514762171229455412897280422741676367167628005804183281978089491423480927107097217712217999709061002820883 : Int) * 1) * (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) = (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348 : Int) * 1 * 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH1)) = N3.frac (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348) (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348 : Int) * 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 = (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348 : Int) * 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P02LogY ^ 2) * q11EdgeS001G036082P02LogH1)) = q11EdgeS001G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 0 5 q11EdgeS001G036082P02LogH1 q11EdgeS001G036082P02LogH0 q11EdgeS001G036082P02LogH1_exact hBridge32
theorem q11EdgeS001G036082P02LogP0_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P02LogP0 := by
  have hBridge1 : q11EdgeS001G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P02LogP1_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P02LogP1 := by
  have hBridge1 : q11EdgeS001G036082P02LogP1 = N3.frac (10974447140473718151121) (4385942790885077269321681) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10974447140473718151121 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 1 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP0 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10974447140473718151121 : Int) * 4385942790885077269321681 = (10974447140473718151121 : Int) * 4385942790885077269321681 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP0 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 0 q11EdgeS001G036082P02LogP0 q11EdgeS001G036082P02LogP1 q11EdgeS001G036082P02LogP0_exact hBridge19
theorem q11EdgeS001G036082P02LogP2_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P02LogP2 := by
  have hBridge1 : q11EdgeS001G036082P02LogP2 = N3.frac (120438490039051769217696301374581498593556641) (19236494164916780636731991717929903443041856665761) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP1 = N3.frac (10974447140473718151121) (4385942790885077269321681) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19236494164916780636731991717929903443041856665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10974447140473718151121 : Int) * (10974447140473718151121 : Int) * (19236494164916780636731991717929903443041856665761 : Int) = (120438490039051769217696301374581498593556641 : Int) * 4385942790885077269321681 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP1 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (120438490039051769217696301374581498593556641) (19236494164916780636731991717929903443041856665761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19236494164916780636731991717929903443041856665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19236494164916780636731991717929903443041856665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120438490039051769217696301374581498593556641 : Int) * 19236494164916780636731991717929903443041856665761 = (120438490039051769217696301374581498593556641 : Int) * 19236494164916780636731991717929903443041856665761 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP1 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 1 q11EdgeS001G036082P02LogP1 q11EdgeS001G036082P02LogP2 q11EdgeS001G036082P02LogP1_exact hBridge19
theorem q11EdgeS001G036082P02LogP3_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P02LogP3 := by
  have hBridge1 : q11EdgeS001G036082P02LogP3 = N3.frac (1321745842612044075828191791210665068379018459629329853818111144561) (84370162904519608710493282735289800958046208012024490633072339180807664241) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP2 = N3.frac (120438490039051769217696301374581498593556641) (19236494164916780636731991717929903443041856665761) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (19236494164916780636731991717929903443041856665761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84370162904519608710493282735289800958046208012024490633072339180807664241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120438490039051769217696301374581498593556641 : Int) * (10974447140473718151121 : Int) * (84370162904519608710493282735289800958046208012024490633072339180807664241 : Int) = (1321745842612044075828191791210665068379018459629329853818111144561 : Int) * 19236494164916780636731991717929903443041856665761 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP2 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (1321745842612044075828191791210665068379018459629329853818111144561) (84370162904519608710493282735289800958046208012024490633072339180807664241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84370162904519608710493282735289800958046208012024490633072339180807664241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84370162904519608710493282735289800958046208012024490633072339180807664241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1321745842612044075828191791210665068379018459629329853818111144561 : Int) * 84370162904519608710493282735289800958046208012024490633072339180807664241 = (1321745842612044075828191791210665068379018459629329853818111144561 : Int) * 84370162904519608710493282735289800958046208012024490633072339180807664241 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP2 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 2 q11EdgeS001G036082P02LogP2 q11EdgeS001G036082P02LogP3 q11EdgeS001G036082P02LogP2_exact hBridge19
theorem q11EdgeS001G036082P02LogP4_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P02LogP4 := by
  have hBridge1 : q11EdgeS001G036082P02LogP4 = N3.frac (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881) (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP3 = N3.frac (1321745842612044075828191791210665068379018459629329853818111144561) (84370162904519608710493282735289800958046208012024490633072339180807664241) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (84370162904519608710493282735289800958046208012024490633072339180807664241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1321745842612044075828191791210665068379018459629329853818111144561 : Int) * (10974447140473718151121 : Int) * (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 : Int) = (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881 : Int) * 84370162904519608710493282735289800958046208012024490633072339180807664241 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP3 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881) (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881 : Int) * 370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 = (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881 : Int) * 370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP3 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 3 q11EdgeS001G036082P02LogP3 q11EdgeS001G036082P02LogP4 q11EdgeS001G036082P02LogP3_exact hBridge19
theorem q11EdgeS001G036082P02LogP5_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P02LogP5 := by
  have hBridge1 : q11EdgeS001G036082P02LogP5 = N3.frac (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601) (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP4 = N3.frac (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881) (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14505429882886772234340688311311252539350929084695592139515123447964557819565922075202881 : Int) * (10974447140473718151121 : Int) * (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 : Int) = (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601 : Int) * 370042707756877349633166812163996559648273195156250927820619979148649678567483060210714628069709121 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP4 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601) (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601 : Int) * 1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 = (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601 : Int) * 1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP4 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 4 q11EdgeS001G036082P02LogP4 q11EdgeS001G036082P02LogP5 q11EdgeS001G036082P02LogP4_exact hBridge19
theorem q11EdgeS001G036082P02LogP6_exact : (q11EdgeS001G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P02LogP6 := by
  have hBridge1 : q11EdgeS001G036082P02LogP6 = N3.frac (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721) (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081) := rfl
  have hBridge2 : q11EdgeS001G036082P02LogP5 = N3.frac (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601) (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401) := rfl
  have hBridge3 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hInt4 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge8 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge10 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge9.trans hBridge8
  have hInt11 : (1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159189073499588757916328001924740514091554443373984397349503808235690985349487714540694194034453008308292579601 : Int) * (10974447140473718151121 : Int) * (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 : Int) = (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721 : Int) * 1622986146405869673851754953533186505013041544688437497744673380042218803692858514435072220116200722489119372711162648752401 * 4385942790885077269321681 := rfl
  have hBridge15 : (q11EdgeS001G036082P02LogP5 * (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721) (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721 : Int) * 7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 = (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721 : Int) * 7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 := rfl
  have hBridge19 : (q11EdgeS001G036082P02LogP5 * (q11EdgeS001G036082P02LogY ^ 2)) = q11EdgeS001G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02LogY ^ 2) 5 q11EdgeS001G036082P02LogP5 q11EdgeS001G036082P02LogP6 q11EdgeS001G036082P02LogP5_exact hBridge19
def q11EdgeS001G036082P02LogPositive : QI := ⟨((1414155649969 : Rat) / 1099511627776), ((1414155649971 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P02LogPositive_exact : logPos q11EdgeS001G036082P02LogArgument q11EdgeS001G036082P02LogK = q11EdgeS001G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P02LogArgument q11EdgeS001G036082P02LogK q11EdgeS001G036082P02LogDown q11EdgeS001G036082P02LogUp q11EdgeS001G036082P02LogY q11EdgeS001G036082P02LogH0 q11EdgeS001G036082P02LogP6 q11EdgeS001G036082P02LogPositive
    q11EdgeS001G036082P02LogDown_exact q11EdgeS001G036082P02LogUp_exact q11EdgeS001G036082P02LogY_exact q11EdgeS001G036082P02LogH0_exact q11EdgeS001G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02LogDown = N3.frac (994752632265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P02LogUp = N3.frac (497376316133) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P02LogY = N3.frac (-104758995511) (2094264260041) := rfl
  have hBridge7 : q11EdgeS001G036082P02LogH0 = N3.frac (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348) (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465) := rfl
  have hBridge8 : q11EdgeS001G036082P02LogP6 = N3.frac (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721) (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (994752632265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994752632264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2094264260041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094264260040 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104758995511 : Int) * 1 < (0 : Int) * 2094264260041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104758995510 rfl
  have hBridge16 : q11EdgeS001G036082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P02LogY) = N3.frac (104758995511) (2094264260041) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104758995511) (2094264260041))
  have hInt18 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104758995511 : Int) * (5628344523094318533480845676163720695283086232768177606052460889852092338077732842008948723629742600642510844443887638929890348 : Int) * (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) = (-589619718629199151078524015393718976018218629532787418936100476790518406698642709165072731560557384726794259268866044458044771809854227828 : Int) * 2094264260041 * 5623646997296338419896330913992491239870188952345435929685293261846288154795754752517525242702635503424798626444178577927069465 := rfl
  have hBridge22 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0) = N3.frac (-589619718629199151078524015393718976018218629532787418936100476790518406698642709165072731560557384726794259268866044458044771809854227828) (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-589619718629199151078524015393718976018218629532787418936100476790518406698642709165072731560557384726794259268866044458044771809854227828 : Int) * (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) = (-1179239437258398302157048030787437952036437259065574837872200953581036813397285418330145463121114769453588518537732088916089543619708455656 : Int) * 1 * 11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) = N3.frac (-1179239437258398302157048030787437952036437259065574837872200953581036813397285418330145463121114769453588518537732088916089543619708455656) (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14907652358287425524042155907069958685551171306835193197277452172737470646910912448065045977137535922107184894212137653757333631874236672343944975428780759409321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104758995511 : Int) * (1747012072462222389067888363578842783603377564963049237732921826574795736976627415889903829492729359807198045355777603920909439882721 : Int) * (14907652358287425524042155907069958685551171306835193197277452172737470646910912448065045977137535922107184894212137653757333631874236672343944975428780759409321 : Int) = (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 2094264260041 * 7118324388535176656317581270360282925071929416828821827474375405619069894875888576914899242698256739174146231147542793038107033044470846286190106081 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) = N3.frac (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431) (14907652358287425524042155907069958685551171306835193197277452172737470646910912448065045977137535922107184894212137653757333631874236672343944975428780759409321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2094264260041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104758995511 : Int) * (-104758995511 : Int) * (4385942790885077269321681 : Int) = (10974447140473718151121 : Int) * 2094264260041 * 2094264260041 := rfl
  have hBridge37 : (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) = N3.frac (10974447140473718151121) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P02LogY ^ 2) = (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogY) := pow_two q11EdgeS001G036082P02LogY
  have hBridge39 : (q11EdgeS001G036082P02LogY ^ 2) = N3.frac (10974447140473718151121) (4385942790885077269321681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4385942790885077269321681 - (10974447140473718151121 : Int) * 1) * (4385942790885077269321681 : Int) = (4374968343744603551170560 : Int) * 1 * 4385942790885077269321681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2)) = N3.frac (4374968343744603551170560) (4385942790885077269321681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14907652358287425524042155907069958685551171306835193197277452172737470646910912448065045977137535922107184894212137653757333631874236672343944975428780759409321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4385942790885077269321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14870350630792350558246560667412043952128621424005559306396194855054740922501423161563965352747139328209517846233996664118784488444405852375978120761851206696960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4374968343744603551170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 4385942790885077269321681 * (14870350630792350558246560667412043952128621424005559306396194855054740922501423161563965352747139328209517846233996664118784488444405852375978120761851206696960 : Int) = (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 14907652358287425524042155907069958685551171306835193197277452172737470646910912448065045977137535922107184894212137653757333631874236672343944975428780759409321 * (4374968343744603551170560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))) = N3.frac (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431) (14870350630792350558246560667412043952128621424005559306396194855054740922501423161563965352747139328209517846233996664118784488444405852375978120761851206696960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14870350630792350558246560667412043952128621424005559306396194855054740922501423161563965352747139328209517846233996664118784488444405852375978120761851206696960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * (7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 : Int) = (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 1 * 14870350630792350558246560667412043952128621424005559306396194855054740922501423161563965352747139328209517846233996664118784488444405852375978120761851206696960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2)))) = N3.frac (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431) (7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G036082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G036082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497376316133 : Int) * 1099511627776 - (994752632265 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994752632265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (994752632265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (994752632265 : Int) = (1 : Int) * 1099511627776 * (994752632265 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) / q11EdgeS001G036082P02LogDown) = N3.frac (1) (994752632265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1179239437258398302157048030787437952036437259065574837872200953581036813397285418330145463121114769453588518537732088916089543619708455656 : Int) * 7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 - (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065) * (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) = (-24567310512860449637050251499813677219233238715974830945703144058289104379469894417315459859618689210270305815355928500836748464657604503061075054260056164419639 : Int) * 11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 * 7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) = N3.frac (-24567310512860449637050251499813677219233238715974830945703144058289104379469894417315459859618689210270305815355928500836748464657604503061075054260056164419639) (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24567310512860449637050251499813677219233238715974830945703144058289104379469894417315459859618689210270305815355928500836748464657604503061075054260056164419639 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) * (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Int) = (30095573686437585610089754283300947024643165830286077646448309889706267940107149907432043724294082211792968717092679265032916628815707395007698358630421736804728874313607689081 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogK : Rat) * L2.lo)) = N3.frac (30095573686437585610089754283300947024643165830286077646448309889706267940107149907432043724294082211792968717092679265032916628815707395007698358630421736804728874313607689081) (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1179239437258398302157048030787437952036437259065574837872200953581036813397285418330145463121114769453588518537732088916089543619708455656 : Int) * 7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 + (183015229856732761973446612554405127062080974732402185976535129447062947115676448173129965344050544411180163858913880407064888011711493605465431 : Int) * 11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065) * (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) = (-24567310512860437558045080955451386971756810125236444848358811719744829928151350911160950224973109783692593108019997362945933776341497636778466281301478203701193 : Int) * 11777402917524607708542908613523357879496915903178567388705945599020599919985794592269224084293173877580471416699550824494497788781830748065 * 7435175315396175279123280333706021976064310712002779653198097427527370461250711580781982676373569664104758923116998332059392244222202926187989060380925603348480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) = N3.frac (-24567310512860437558045080955451386971756810125236444848358811719744829928151350911160950224973109783692593108019997362945933776341497636778466281301478203701193) (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994752632265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24567310512860437558045080955451386971756810125236444848358811719744829928151350911160950224973109783692593108019997362945933776341497636778466281301478203701193 : Int) * 994752632265 + (1 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) * (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) = (-24567310512613782482753246805010323146408301963166291521488799379898129281222047230982290484650391444672599000504875346187747796978297862376577836388368186324937 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 * 994752632265 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) / q11EdgeS001G036082P02LogDown)) = N3.frac (-24567310512613782482753246805010323146408301963166291521488799379898129281222047230982290484650391444672599000504875346187747796978297862376577836388368186324937) (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24567310512613782482753246805010323146408301963166291521488799379898129281222047230982290484650391444672599000504875346187747796978297862376577836388368186324937 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840) * (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Int) = (30095573686461109623111960233620189658581676081792228547731058034369426219083487494459591162477947256380038960116714599856516897809564638602861427973068657125536262427119832199 : Int) * 245360785408073784211068251012298725210122253496091728555537215108403225221273482165805428320327798915457044462860944957959944059332696564203638992570544910499840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) / q11EdgeS001G036082P02LogDown)) + ((q11EdgeS001G036082P02LogK : Rat) * L2.hi)) = N3.frac (30095573686461109623111960233620189658581676081792228547731058034369426219083487494459591162477947256380038960116714599856516897809564638602861427973068657125536262427119832199) (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414155649969 : Int) * 23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 ≤ (30095573686437585610089754283300947024643165830286077646448309889706267940107149907432043724294082211792968717092679265032916628815707395007698358630421736804728874313607689081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7593312437048801523320968102545416969373659047657333743444035493726652451453337133932514634045177030288390953749624037449001614226487474835705382341846354902904928520011513856 rfl
  have hInt115 : (30095573686437585610089754283300947024643165830286077646448309889706267940107149907432043724294082211792968717092679265032916628815707395007698358630421736804728874313607689081 : Int) * 1099511627776 < ((1414155649969 : Int)+1) * 23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15806115492645735087384240772376260163244506301930271595180653141947178078834737566022989623188232747873329747740868302444334115308872533804930965673990829097095071479988486143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogK : Rat) * L2.lo))) = N3.frac (1414155649969) 1099511627776 := root129_rdn_cert (1414155649969 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414155649971 : Int)-1) * 23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 < (30095573686461109623111960233620189658581676081792228547731058034369426219083487494459591162477947256380038960116714599856516897809564638602861427973068657125536262427119832199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058810357223750582439214524852848362746626843753627370052433392456481220716007544577202729848187922335669936297041279743105534977424199289146692690312598157635268534467559423 rfl
  have hInt119 : (30095573686461109623111960233620189658581676081792228547731058034369426219083487494459591162477947256380038960116714599856516897809564638602861427973068657125536262427119832199 : Int) * 1099511627776 ≤ (1414155649971 : Int) * 23399427929694536610705208874921677132618165349587605338624688635673830530288074699955504257233409778161720701490492339893335729535360008640636348015837184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13340617572470786028265994350068828769871538505833977968572255243217349309572067155378301527385221855826050765193451060150230194557935809351489655325524585842364731465532440576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) / q11EdgeS001G036082P02LogDown)) + ((q11EdgeS001G036082P02LogK : Rat) * L2.hi))) = N3.frac (1414155649971) 1099511627776 := root129_rup_cert (1414155649971 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P02LogPositive.lo = N3.frac (1414155649969) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G036082P02LogPositive.hi = N3.frac (1414155649971) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414155649969 : Int) * 1099511627776 = (1414155649969 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogK : Rat) * L2.lo))) = q11EdgeS001G036082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414155649971 : Int) * 1099511627776 = (1414155649971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P02LogY * q11EdgeS001G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P02LogY) * q11EdgeS001G036082P02LogP6) / ((1 : Rat) - (q11EdgeS001G036082P02LogY ^ 2))))) + ((q11EdgeS001G036082P02LogUp - q11EdgeS001G036082P02LogDown) / q11EdgeS001G036082P02LogDown)) + ((q11EdgeS001G036082P02LogK : Rat) * L2.hi))) = q11EdgeS001G036082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P02LogValue : QI := ⟨((1414155649969 : Rat) / 1099511627776), ((1414155649971 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P02LogValue_exact : logI q11EdgeS001G036082P02LogArgument = q11EdgeS001G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P02LogArgument q11EdgeS001G036082P02LogK q11EdgeS001G036082P02LogPositive q11EdgeS001G036082P02LogValue q11EdgeS001G036082P02LogK_exact q11EdgeS001G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02LogArgument = N3.frac (1390040240372511757351927327275359614361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (1390040240372511757351927327275359614361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390040240372511757351927327275359614360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P02LogPositive.lo = N3.frac (1414155649969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082P02LogPositive.hi = N3.frac (1414155649971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082P02LogValue.lo = N3.frac (1414155649969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082P02LogValue.hi = N3.frac (1414155649971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1414155649969 : Int) * 1099511627776 = (1414155649969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082P02LogPositive.lo = q11EdgeS001G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414155649971 : Int) * 1099511627776 = (1414155649971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082P02LogPositive.hi = q11EdgeS001G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P02AtanMagnitude : Rat := ((37190554502780246981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082P02AtanReduced : Rat := ((2627336321875000000 : Rat) / 37190554502780246981)
def q11EdgeS001G036082P02AtanRatio : Rat := ((2627336321875000000 : Rat) / 37190554502780246981)
def q11EdgeS001G036082P02AtanDown : Rat := ((19418820683 : Rat) / 274877906944)
def q11EdgeS001G036082P02AtanUp : Rat := ((77675282733 : Rat) / 1099511627776)
def q11EdgeS001G036082P02AtanIndex : Nat := 0
theorem q11EdgeS001G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P02AtanArgument = q11EdgeS001G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P02AtanArgument = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (37190554502780246981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37190554502780246981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P02AtanMagnitude = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37190554502780246981 : Int) * 2627336321875000000 = (37190554502780246981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082P02AtanArgument = q11EdgeS001G036082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P02AtanMagnitude = q11EdgeS001G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P02AtanMagnitude = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (37190554502780246981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34563218180905246980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (37190554502780246981 : Int) = (2627336321875000000 : Int) * 1 * (37190554502780246981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P02AtanMagnitude) = N3.frac (2627336321875000000) (37190554502780246981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P02AtanReduced = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hInt14 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 37190554502780246981 = (2627336321875000000 : Int) * 37190554502780246981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P02AtanMagnitude) = q11EdgeS001G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P02AtanIndex_exact : atIdx q11EdgeS001G036082P02AtanReduced = q11EdgeS001G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P02AtanReduced = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (37190554502780246981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37190554502780246980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 37190554502780246981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16171863927780246980 rfl
  have hBridge13 : q11EdgeS001G036082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P02AtanIndex]
theorem q11EdgeS001G036082P02AtanRatio_exact : (q11EdgeS001G036082P02AtanReduced - (q11EdgeS001G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P02AtanReduced * ((q11EdgeS001G036082P02AtanIndex : Rat) / 4)) = q11EdgeS001G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P02AtanReduced = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 37190554502780246981) * (37190554502780246981 : Int) = (2627336321875000000 : Int) * 37190554502780246981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P02AtanReduced - ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (37190554502780246981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 37190554502780246981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P02AtanReduced * ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P02AtanReduced * ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (37190554502780246981 : Int) = (2627336321875000000 : Int) * 37190554502780246981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P02AtanReduced - ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P02AtanReduced * ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (37190554502780246981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P02AtanRatio = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hInt35 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (37190554502780246981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 37190554502780246981 = (2627336321875000000 : Int) * 37190554502780246981 := rfl
  have hBridge38 : ((q11EdgeS001G036082P02AtanReduced - ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P02AtanReduced * ((q11EdgeS001G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P02AtanDown_exact : rdn q11EdgeS001G036082P02AtanRatio = q11EdgeS001G036082P02AtanDown := by
  have hBridge1 : q11EdgeS001G036082P02AtanRatio = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hInt2 : 0 < (37190554502780246981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77675282732 : Int) * 37190554502780246981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16478562086035567908 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((77675282732 : Int)+1) * 37190554502780246981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20711992416744679072 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P02AtanRatio) = N3.frac (77675282732) 1099511627776 := root129_rdn_cert (77675282732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77675282732 : Int) * 274877906944 = (19418820683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P02AtanRatio) = q11EdgeS001G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P02AtanUp_exact : rup q11EdgeS001G036082P02AtanRatio = q11EdgeS001G036082P02AtanUp := by
  have hBridge1 : q11EdgeS001G036082P02AtanRatio = N3.frac (2627336321875000000) (37190554502780246981) := rfl
  have hInt2 : 0 < (37190554502780246981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77675282733 : Int)-1) * 37190554502780246981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16478562086035567907 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (77675282733 : Int) * 37190554502780246981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20711992416744679073 rfl
  have hBridge5 : (rup q11EdgeS001G036082P02AtanRatio) = N3.frac (77675282733) 1099511627776 := root129_rup_cert (77675282733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P02AtanUp = N3.frac (77675282733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77675282733 : Int) * 1099511627776 = (77675282733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P02AtanRatio) = q11EdgeS001G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P02AtanH0 : Rat := ((8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G036082P02AtanH1 : Rat := ((37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G036082P02AtanH2 : Rat := ((297870368908483202323130328417784167094611583885595130466640162177495053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G036082P02AtanH3 : Rat := ((563005148428825604136470826675063617359817211919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G036082P02AtanH4 : Rat := ((827742685614590980332095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P02AtanP1 : Rat := ((377090596718508586489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G036082P02AtanP2 : Rat := ((142197318133520878736763703746420793347121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G036082P02AtanP3 : Rat := ((53621271546740989795932686506826514527299850694953884827648169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G036082P02AtanP4 : Rat := ((20220077284365745724569878403612735575114440971428014346865265439071513294398988641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G036082P02AtanP5 : Rat := ((7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G036082P02AtanP6 : Rat := ((2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G036082P02AtanH6_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 6 0 = q11EdgeS001G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P02AtanH5_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 5 1 = q11EdgeS001G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-377090596718508586489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH6)) = q11EdgeS001G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 5 0 q11EdgeS001G036082P02AtanH6 q11EdgeS001G036082P02AtanH5 q11EdgeS001G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8970d7411b9e938f : q11EdgeS001G036082P02AtanH4 = N3.frac (827742685614590980332095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanH4_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 4 2 = q11EdgeS001G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH4 = N3.frac (827742685614590980332095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8970d7411b9e938f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-377090596718508586489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-377090596718508586489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH5) = N3.frac (-377090596718508586489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-377090596718508586489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827742685614590980332095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH5)) = N3.frac (827742685614590980332095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827742685614590980332095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827742685614590980332095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH5)) = q11EdgeS001G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 4 1 q11EdgeS001G036082P02AtanH5 q11EdgeS001G036082P02AtanH4 q11EdgeS001G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26ec6b6c940445a5 : q11EdgeS001G036082P02AtanH3 = N3.frac (563005148428825604136470826675063617359817211919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanH3_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 3 3 = q11EdgeS001G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH3 = N3.frac (563005148428825604136470826675063617359817211919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_26ec6b6c940445a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH4 = N3.frac (827742685614590980332095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8970d7411b9e938f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-377090596718508586489 : Int) * (827742685614590980332095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-312133983247786966087202460990922378250064455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH4) = N3.frac (-312133983247786966087202460990922378250064455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-312133983247786966087202460990922378250064455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563005148428825604136470826675063617359817211919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH4)) = N3.frac (563005148428825604136470826675063617359817211919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563005148428825604136470826675063617359817211919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563005148428825604136470826675063617359817211919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH4)) = q11EdgeS001G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 3 2 q11EdgeS001G036082P02AtanH4 q11EdgeS001G036082P02AtanH3 q11EdgeS001G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10a2535fd1f77176 : q11EdgeS001G036082P02AtanH2 = N3.frac (297870368908483202323130328417784167094611583885595130466640162177495053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanH2_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 2 4 = q11EdgeS001G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH2 = N3.frac (297870368908483202323130328417784167094611583885595130466640162177495053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10a2535fd1f77176
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH3 = N3.frac (563005148428825604136470826675063617359817211919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_26ec6b6c940445a5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-377090596718508586489 : Int) * (563005148428825604136470826675063617359817211919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-212303947376618344027506973417899562935414694306947440767333653162391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH3) = N3.frac (-212303947376618344027506973417899562935414694306947440767333653162391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-212303947376618344027506973417899562935414694306947440767333653162391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297870368908483202323130328417784167094611583885595130466640162177495053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH3)) = N3.frac (297870368908483202323130328417784167094611583885595130466640162177495053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297870368908483202323130328417784167094611583885595130466640162177495053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297870368908483202323130328417784167094611583885595130466640162177495053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH3)) = q11EdgeS001G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 2 3 q11EdgeS001G036082P02AtanH3 q11EdgeS001G036082P02AtanH2 q11EdgeS001G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1348752e6b5f12bc : q11EdgeS001G036082P02AtanH1 = N3.frac (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanH1_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 1 5 = q11EdgeS001G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH1 = N3.frac (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1348752e6b5f12bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH2 = N3.frac (297870368908483202323130328417784167094611583885595130466640162177495053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10a2535fd1f77176
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-377090596718508586489 : Int) * (297870368908483202323130328417784167094611583885595130466640162177495053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-112324115156462217941409039630930541870259120304556618628487504353175429217971278857820138917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH2) = N3.frac (-112324115156462217941409039630930541870259120304556618628487504353175429217971278857820138917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-112324115156462217941409039630930541870259120304556618628487504353175429217971278857820138917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH2)) = N3.frac (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH2)) = q11EdgeS001G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 1 4 q11EdgeS001G036082P02AtanH2 q11EdgeS001G036082P02AtanH1 q11EdgeS001G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c79c5a4e0b53b3e4 : q11EdgeS001G036082P02AtanH0 = N3.frac (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanH0_exact : hsum (-q11EdgeS001G036082P02AtanDown ^ 2) 0 6 = q11EdgeS001G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge8 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (-377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P02AtanH0 = N3.frac (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c79c5a4e0b53b3e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P02AtanH1 = N3.frac (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1348752e6b5f12bc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-377090596718508586489 : Int) * (37532100727504840656299467282174377874360876794641945293127387999715790990408491051411363369563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-14153002259433970597651268895780545638970770902494090777185666686170301773073022292288343916254064052685063255634307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH1) = N3.frac (-14153002259433970597651268895780545638970770902494090777185666686170301773073022292288343916254064052685063255634307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-14153002259433970597651268895780545638970770902494090777185666686170301773073022292288343916254064052685063255634307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH1)) = N3.frac (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P02AtanDown ^ 2)) * q11EdgeS001G036082P02AtanH1)) = q11EdgeS001G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P02AtanDown ^ 2) 0 5 q11EdgeS001G036082P02AtanH1 q11EdgeS001G036082P02AtanH0 q11EdgeS001G036082P02AtanH1_exact hBridge33
theorem q11EdgeS001G036082P02AtanP0_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2912693fc29a9bc6 : q11EdgeS001G036082P02AtanP1 = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP1_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP1 = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2912693fc29a9bc6
  have hBridge2 : q11EdgeS001G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP0 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377090596718508586489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (377090596718508586489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP0 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 0 q11EdgeS001G036082P02AtanP0 q11EdgeS001G036082P02AtanP1 q11EdgeS001G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56a2de50cbcfaaf7 : q11EdgeS001G036082P02AtanP2 = N3.frac (142197318133520878736763703746420793347121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP2_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP2 = N3.frac (142197318133520878736763703746420793347121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56a2de50cbcfaaf7
  have hBridge2 : q11EdgeS001G036082P02AtanP1 = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2912693fc29a9bc6
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377090596718508586489 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (142197318133520878736763703746420793347121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP1 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (142197318133520878736763703746420793347121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142197318133520878736763703746420793347121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (142197318133520878736763703746420793347121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP1 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 1 q11EdgeS001G036082P02AtanP1 q11EdgeS001G036082P02AtanP2 q11EdgeS001G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8bc6e1b5cbca57f6 : q11EdgeS001G036082P02AtanP3 = N3.frac (53621271546740989795932686506826514527299850694953884827648169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP3_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP3 = N3.frac (53621271546740989795932686506826514527299850694953884827648169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8bc6e1b5cbca57f6
  have hBridge2 : q11EdgeS001G036082P02AtanP2 = N3.frac (142197318133520878736763703746420793347121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56a2de50cbcfaaf7
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142197318133520878736763703746420793347121 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (53621271546740989795932686506826514527299850694953884827648169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP2 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (53621271546740989795932686506826514527299850694953884827648169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53621271546740989795932686506826514527299850694953884827648169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (53621271546740989795932686506826514527299850694953884827648169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP2 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 2 q11EdgeS001G036082P02AtanP2 q11EdgeS001G036082P02AtanP3 q11EdgeS001G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e8e446a52759180 : q11EdgeS001G036082P02AtanP4 = N3.frac (20220077284365745724569878403612735575114440971428014346865265439071513294398988641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP4_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP4 = N3.frac (20220077284365745724569878403612735575114440971428014346865265439071513294398988641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4e8e446a52759180
  have hBridge2 : q11EdgeS001G036082P02AtanP3 = N3.frac (53621271546740989795932686506826514527299850694953884827648169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8bc6e1b5cbca57f6
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53621271546740989795932686506826514527299850694953884827648169 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20220077284365745724569878403612735575114440971428014346865265439071513294398988641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP3 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (20220077284365745724569878403612735575114440971428014346865265439071513294398988641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20220077284365745724569878403612735575114440971428014346865265439071513294398988641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20220077284365745724569878403612735575114440971428014346865265439071513294398988641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP3 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 3 q11EdgeS001G036082P02AtanP3 q11EdgeS001G036082P02AtanP4 q11EdgeS001G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1157a73219cad080 : q11EdgeS001G036082P02AtanP5 = N3.frac (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP5_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP5 = N3.frac (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1157a73219cad080
  have hBridge2 : q11EdgeS001G036082P02AtanP4 = N3.frac (20220077284365745724569878403612735575114440971428014346865265439071513294398988641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4e8e446a52759180
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20220077284365745724569878403612735575114440971428014346865265439071513294398988641 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP4 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP4 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 4 q11EdgeS001G036082P02AtanP4 q11EdgeS001G036082P02AtanP5 q11EdgeS001G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59964d4026490b73 : q11EdgeS001G036082P02AtanP6 = N3.frac (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanP6_exact : (q11EdgeS001G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P02AtanP6 = N3.frac (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59964d4026490b73
  have hBridge2 : q11EdgeS001G036082P02AtanP5 = N3.frac (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1157a73219cad080
  have hBridge3 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19418820683 : Int) * (19418820683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377090596718508586489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P02AtanDown ^ 2) = (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanDown) := pow_two q11EdgeS001G036082P02AtanDown
  have hBridge10 : (q11EdgeS001G036082P02AtanDown ^ 2) = N3.frac (377090596718508586489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7624801008855839685550476950316953460496701783156610367948144300299853053565895058176709085236077071449 : Int) * (377090596718508586489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P02AtanP5 * (q11EdgeS001G036082P02AtanDown ^ 2)) = N3.frac (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P02AtanP5 * (q11EdgeS001G036082P02AtanDown ^ 2)) = q11EdgeS001G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P02AtanDown ^ 2) 5 q11EdgeS001G036082P02AtanP5 q11EdgeS001G036082P02AtanP6 q11EdgeS001G036082P02AtanP5_exact hBridge19
def q11EdgeS001G036082P02AtanSeries : QI := ⟨((162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Rat) / (45045 * 2 ^ 494)), ((162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G036082P02AtanShifted : QI := ⟨((162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Rat) / (45045 * 2 ^ 494)), ((162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G036082P02AtanPositive : QI := ⟨((65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G036082P02AtanValue : QI := ⟨((1649562377249 : Rat) / 1099511627776), ((1649562377251 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5ff8b847210c2cf3 : q11EdgeS001G036082P02AtanSeries.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_601cc9ac61d83417 : q11EdgeS001G036082P02AtanSeries.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanSeries_exact : atser q11EdgeS001G036082P02AtanRatio = q11EdgeS001G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P02AtanRatio q11EdgeS001G036082P02AtanDown q11EdgeS001G036082P02AtanUp q11EdgeS001G036082P02AtanH0 q11EdgeS001G036082P02AtanP6 q11EdgeS001G036082P02AtanSeries
    q11EdgeS001G036082P02AtanDown_exact q11EdgeS001G036082P02AtanUp_exact q11EdgeS001G036082P02AtanH0_exact q11EdgeS001G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02AtanDown = N3.frac (19418820683) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G036082P02AtanUp = N3.frac (77675282733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P02AtanH0 = N3.frac (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c79c5a4e0b53b3e4
  have hBridge7 : q11EdgeS001G036082P02AtanP6 = N3.frac (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59964d4026490b73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19418820683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19418820683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19418820683 : Int) * (8518843964647245433811528352791570819023610264857679203250366623670793819366791650742113691907260479409500310895185533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (165425903375941650429076614301029876208514932876549408963457180219071288402548419670782669659546199515425700263906359073342779039 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) = N3.frac (165425903375941650429076614301029876208514932876549408963457180219071288402548419670782669659546199515425700263906359073342779039) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19418820683 : Int) * (2875240762289334860237592484917345800754973442879071263051766935285017919140632649133351561538944769989375949078283649052561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) = N3.frac (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat)) = N3.frac (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((165425903375941650429076614301029876208514932876549408963457180219071288402548419670782669659546199515425700263906359073342779039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) - ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat))) = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((165425903375941650429076614301029876208514932876549408963457180219071288402548419670782669659546199515425700263906359073342779039 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (55833784783348822214294675240238320181163875307695828110780585462608228468233738872695809328322808009464371370224129310362584900919163 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162489962232203896239445719071221066958332602769013110627360228316456412323129069485147733156784469289301645657908164473684166028423922572142051904673747 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) + ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat))) = N3.frac (162489962232203896239445719071221066958332602769013110627360228316456412323129069485147733156784469289301645657908164473684166028423922572142051904673747) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77675282733 : Int) * 274877906944 - (19418820683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G036082P02AtanUp - q11EdgeS001G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((162489962232203896239445719071221066958332602769013110627360228316456412323129069485147733156784469289301645657908164473684166028423922572142051904673747 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) + ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P02AtanUp - q11EdgeS001G036082P02AtanDown)) = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P02AtanSeries.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ff8b847210c2cf3
  have hBridge52 : q11EdgeS001G036082P02AtanSeries.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_601cc9ac61d83417
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) - ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat))) = q11EdgeS001G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanH0) + ((q11EdgeS001G036082P02AtanDown * q11EdgeS001G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P02AtanUp - q11EdgeS001G036082P02AtanDown)) = q11EdgeS001G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2e172b3365d1a2e : q11EdgeS001G036082P02AtanShifted.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05be8e1580e0978a : q11EdgeS001G036082P02AtanShifted.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanShifted_exact : atanS q11EdgeS001G036082P02AtanReduced = q11EdgeS001G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P02AtanReduced q11EdgeS001G036082P02AtanRatio q11EdgeS001G036082P02AtanIndex q11EdgeS001G036082P02AtanSeries q11EdgeS001G036082P02AtanShifted
    q11EdgeS001G036082P02AtanIndex_exact q11EdgeS001G036082P02AtanRatio_exact q11EdgeS001G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02AtanSeries.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ff8b847210c2cf3
  have hBridge5 : q11EdgeS001G036082P02AtanSeries.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_601cc9ac61d83417
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P02AtanSeries.lo) = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P02AtanSeries.hi) = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P02AtanShifted.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f2e172b3365d1a2e
  have hBridge17 : q11EdgeS001G036082P02AtanShifted.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05be8e1580e0978a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P02AtanSeries.lo) = q11EdgeS001G036082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P02AtanSeries.hi) = q11EdgeS001G036082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8109f8525cf6fd00 : q11EdgeS001G036082P02AtanPositive.lo = N3.frac (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecc7af4bbaeffc22 : q11EdgeS001G036082P02AtanPositive.hi = N3.frac (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P02AtanPositive_exact : atanP q11EdgeS001G036082P02AtanMagnitude = q11EdgeS001G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P02AtanMagnitude q11EdgeS001G036082P02AtanReduced q11EdgeS001G036082P02AtanShifted q11EdgeS001G036082P02AtanPositive
    q11EdgeS001G036082P02AtanReduced_exact q11EdgeS001G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02AtanMagnitude = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (37190554502780246981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34563218180905246980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P02AtanShifted.lo = N3.frac (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f2e172b3365d1a2e
  have hBridge24 : q11EdgeS001G036082P02AtanShifted.hi = N3.frac (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05be8e1580e0978a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (162489962234299285060943038263847901577616773281010536233258483806080714788542950876064085761983078945583340365791975531972438667464950804485152524163027 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P02AtanShifted.hi) = N3.frac (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (162489962232203509311317170463883121896233187917454255161704345984367604613671813610124448296974081507343000380848658885590570375207801759428688534874157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P02AtanShifted.lo) = N3.frac (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P02AtanPositive.lo = N3.frac (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8109f8525cf6fd00
  have hBridge46 : q11EdgeS001G036082P02AtanPositive.hi = N3.frac (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecc7af4bbaeffc22
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P02AtanShifted.hi) = q11EdgeS001G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P02AtanShifted.lo) = q11EdgeS001G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P02AtanValue_exact : atanI q11EdgeS001G036082P02AtanArgument = q11EdgeS001G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P02AtanArgument q11EdgeS001G036082P02AtanMagnitude q11EdgeS001G036082P02AtanPositive q11EdgeS001G036082P02AtanValue
    q11EdgeS001G036082P02AtanMagnitude_exact q11EdgeS001G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02AtanArgument = N3.frac (37190554502780246981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (37190554502780246981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37190554502780246981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P02AtanPositive.lo = N3.frac (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8109f8525cf6fd00
  have hBridge10 : q11EdgeS001G036082P02AtanPositive.hi = N3.frac (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecc7af4bbaeffc22
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1649562377249 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1153374402823162245990346854356663660497431692913955411998553799978477772817158068978820263243621165486336120234079082959534859925895797378132683931384978296052645888 rfl
  have hInt13 : (65927020371439997868487039753725444933273450925747928398832464308481516181045850417023288604090200800403784059455348405258672261202205450112816082906638298462286352313 : Int) * 1099511627776 < ((1649562377249 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42790114174984297148567167900653703915266819349693427553767297839498044094412948917995926115661065034793165164879596332142169535222085706253692621668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P02AtanPositive.lo) = N3.frac (1649562377249) 1099511627776 := root129_rdn_cert (1649562377249 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1649562377251 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1161489115391465217455923023200566625933935792948818212479370334838638593964221266054733268361160870616564711169676217098582470443387434903283658026226466087675887615 rfl
  have hInt17 : (65927020371479971618814062109180949127855636108538564821358543136282770071561156139796241080846719481057048065110539954667927057748035001295999470400735864366675947591 : Int) * 1099511627776 ≤ (1649562377251 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42781999462415994177101591731809800949830315249658564753286481304637883273265885720920013110543525329662936573943999198003121924704594068728541647573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G036082P02AtanPositive.hi) = N3.frac (1649562377251) 1099511627776 := root129_rup_cert (1649562377251 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P02AtanValue.lo = N3.frac (1649562377249) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P02AtanValue.hi = N3.frac (1649562377251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649562377249 : Int) * 1099511627776 = (1649562377249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P02AtanPositive.lo) = q11EdgeS001G036082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649562377251 : Int) * 1099511627776 = (1649562377251 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P02AtanPositive.hi) = q11EdgeS001G036082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P02 : EV := ⟨⟨((-523550243731 : Rat) / 1099511627776), ((-32721890233 : Rat) / 68719476736)⟩, ⟨((1414155649969 : Rat) / 2199023255552), ((1414155649971 : Rat) / 2199023255552)⟩, ⟨((1649562377249 : Rat) / 1099511627776), ((1649562377251 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P02AtU_exact : edge q11EdgeS001G036082P02U q11EdgeS001G036082Y = q11EdgeS001G036082P02 := by
  refine q11Edge082_exact q11EdgeS001G036082P02U q11EdgeS001G036082Y q11EdgeS001G036082P02LogArgument q11EdgeS001G036082P02AtanArgument q11EdgeS001G036082P02LogValue q11EdgeS001G036082P02AtanValue q11EdgeS001G036082P02
    q11EdgeS001G036082P02LogArgument_exact q11EdgeS001G036082P02AtanArgument_exact q11EdgeS001G036082P02LogValue_exact q11EdgeS001G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P02U = N3.frac (37190554502780246981) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (37190554502780246981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37190554502780246981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P02LogValue.lo = N3.frac (1414155649969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082P02LogValue.hi = N3.frac (1414155649971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1414155649969 : Int) * (2199023255552 : Int) = (1414155649969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) = N3.frac (1414155649969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414155649971 : Int) * (2199023255552 : Int) = (1414155649971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) = N3.frac (1414155649971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P02AtanValue.lo = N3.frac (1649562377249) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P02AtanValue.hi = N3.frac (1649562377251) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1414155649969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784867605583 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-784867605583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37190554502780246981 : Int) * (-784867605583 : Int) * (43097877039446460548450877440000 : Int) = (-29189661462901191564406834494923 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (-29189661462901191564406834494923) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1649562377249 : Int) * (538723462993080756855635968 : Int) = (108348878723619221025546875 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.lo) = N3.frac (108348878723619221025546875) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29189661462901191564406834494923 : Int) * 538723462993080756855635968 + (108348878723619221025546875 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (-20521751165011653882363084494923 : Int) * 43097877039446460548450877440000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.lo)) = N3.frac (-20521751165011653882363084494923) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414155649971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784867605581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784867605581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37190554502780246981 : Int) * (-784867605581 : Int) * (43097877039446460548450877440000 : Int) = (-29189661462826810455401274000961 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29189661462826810455401274000961) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1649562377251 : Int) * (538723462993080756855635968 : Int) = (108348878723750587841640625 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.hi) = N3.frac (108348878723750587841640625) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29189661462826810455401274000961 : Int) * 538723462993080756855635968 + (108348878723750587841640625 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (-20521751164926763428070024000961 : Int) * 43097877039446460548450877440000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.hi)) = N3.frac (-20521751164926763428070024000961) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-523550243731 : Int) * 43097877039446460548450877440000 ≤ (-20521751165011653882363084494923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34875183259787767727794790858752 rfl
  have hInt80 : (-20521751165011653882363084494923 : Int) * 1099511627776 < ((-523550243731 : Int)+1) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8222693779658692820656086581247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.lo))) = N3.frac (-523550243731) 1099511627776 := root129_rdn_cert (-523550243731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-523550243728 : Int)-1) * 43097877039446460548450877440000 < (-20521751164926763428070024000961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42017470763301917687890275467263 rfl
  have hInt84 : (-20521751164926763428070024000961 : Int) * 1099511627776 ≤ (-523550243728 : Int) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1080406276144542860560601972736 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.hi))) = N3.frac (-523550243728) 1099511627776 := root129_rup_cert (-523550243728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P02.g.lo = N3.frac (-523550243731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-523550243731 : Int) * 1099511627776 = (-523550243731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.lo))) = q11EdgeS001G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P02.g.hi = N3.frac (-32721890233) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-523550243728 : Int) * 68719476736 = (-32721890233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P02AtanValue.hi))) = q11EdgeS001G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P02.l.lo = N3.frac (1414155649969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1414155649969 : Int) * 2199023255552 = (1414155649969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.lo) = q11EdgeS001G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P02.l.hi = N3.frac (1414155649971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414155649971 : Int) * 2199023255552 = (1414155649971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P02LogValue.hi) = q11EdgeS001G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P02.a.lo = N3.frac (1649562377249) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649562377249 : Int) * 1099511627776 = (1649562377249 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P02AtanValue.lo = q11EdgeS001G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P02.a.hi = N3.frac (1649562377251) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649562377251 : Int) * 1099511627776 = (1649562377251 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P02AtanValue.hi = q11EdgeS001G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P02_exact : edge (q11EdgeS001G036082X - pinnedEdge 2) q11EdgeS001G036082Y = q11EdgeS001G036082P02 := by
  rw [q11EdgeS001G036082P02U_exact]
  exact q11EdgeS001G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
