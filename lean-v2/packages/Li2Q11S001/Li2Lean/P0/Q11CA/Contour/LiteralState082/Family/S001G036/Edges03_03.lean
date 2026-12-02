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
def q11EdgeS001G036082P03U : Rat := ((8685180956553847839 : Rat) / 4899661353129711250)
def q11EdgeS001G036082P03LogArgument : Rat := ((75863799257350839694135582159264969921 : Rat) / 24006681375352873006365467508376562500)
def q11EdgeS001G036082P03AtanArgument : Rat := ((8685180956553847839 : Rat) / 656834080468750000)
theorem q11EdgeS001G036082P03U_exact : q11EdgeS001G036082X - pinnedEdge 3 = q11EdgeS001G036082P03U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (20 : Int) * 19598645412518845000) * (4899661353129711250 : Int) = (8685180956553847839 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 3) = N3.frac (8685180956553847839) (4899661353129711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P03U = N3.frac (8685180956553847839) (4899661353129711250) := rfl
  have hInt9 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8685180956553847839 : Int) * 4899661353129711250 = (8685180956553847839 : Int) * 4899661353129711250 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 3) = q11EdgeS001G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P03LogArgument_exact : q11EdgeS001G036082P03U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P03LogArgument := by
  have hBridge1 : q11EdgeS001G036082P03U = N3.frac (8685180956553847839) (4899661353129711250) := rfl
  have hInt2 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8685180956553847839 : Int) * (8685180956553847839 : Int) * (24006681375352873006365467508376562500 : Int) = (75432368248085611343915855596764969921 : Int) * 4899661353129711250 * 4899661353129711250 := rfl
  have hBridge6 : (q11EdgeS001G036082P03U * q11EdgeS001G036082P03U) = N3.frac (75432368248085611343915855596764969921) (24006681375352873006365467508376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03U ^ 2) = (q11EdgeS001G036082P03U * q11EdgeS001G036082P03U) := pow_two q11EdgeS001G036082P03U
  have hBridge8 : (q11EdgeS001G036082P03U ^ 2) = N3.frac (75432368248085611343915855596764969921) (24006681375352873006365467508376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt10 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525467264375000 : Int) * (525467264375000 : Int) * (15364276080225838724073899205361 : Int) = (276115845929746144140625000000 : Int) * 3919729082503769 * 3919729082503769 := rfl
  have hBridge14 : (q11EdgeS001G036082Y * q11EdgeS001G036082Y) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G036082Y ^ 2) = (q11EdgeS001G036082Y * q11EdgeS001G036082Y) := pow_two q11EdgeS001G036082Y
  have hBridge16 : (q11EdgeS001G036082Y ^ 2) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := hBridge15.trans hBridge14
  have hInt17 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75432368248085611343915855596764969921 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 24006681375352873006365467508376562500) * (24006681375352873006365467508376562500 : Int) = (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P03U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P03LogArgument = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := rfl
  have hInt23 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 = (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 := rfl
  have hBridge26 : ((q11EdgeS001G036082P03U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P03AtanArgument_exact : q11EdgeS001G036082P03U / q11EdgeS001G036082Y = q11EdgeS001G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P03U = N3.frac (8685180956553847839) (4899661353129711250) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8685180956553847839 : Int) * 3919729082503769 * (656834080468750000 : Int) = (8685180956553847839 : Int) * 4899661353129711250 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P03U / q11EdgeS001G036082Y) = N3.frac (8685180956553847839) (656834080468750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P03AtanArgument = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hInt10 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8685180956553847839 : Int) * 656834080468750000 = (8685180956553847839 : Int) * 656834080468750000 := rfl
  have hBridge13 : (q11EdgeS001G036082P03U / q11EdgeS001G036082Y) = q11EdgeS001G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P03LogK : Int := 2
def q11EdgeS001G036082P03LogDown : Rat := ((868644942073 : Rat) / 1099511627776)
def q11EdgeS001G036082P03LogUp : Rat := ((434322471037 : Rat) / 549755813888)
def q11EdgeS001G036082P03LogY : Rat := ((-230866685703 : Rat) / 1968156569849)
theorem q11EdgeS001G036082P03LogK_exact : logRed q11EdgeS001G036082P03LogArgument = q11EdgeS001G036082P03LogK := by
  have hBridge1 : q11EdgeS001G036082P03LogArgument = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := rfl
  have hInt2 : (24006681375352873006365467508376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1086107720323752985794736941471266519 : Int) * 75863799257350839694135582159264969921 + (3432221920981321259186864054717539878 : Int) * 24006681375352873006365467508376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P03LogArgument.num = (75863799257350839694135582159264969921 : Int) ∧ q11EdgeS001G036082P03LogArgument.den = (24006681375352873006365467508376562500 : Nat) := N3.canonical hInt2 (-1086107720323752985794736941471266519) (3432221920981321259186864054717539878) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 75863799257350839694135582159264969921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75863799257350839694135582159264969921 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75863799257350839694135582159264969921 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 24006681375352873006365467508376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24006681375352873006365467508376562500 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24006681375352873006365467508376562500 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48013362750705746012730935016753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75863799257350839694135582159264969921 : Int) * 1 * (48013362750705746012730935016753125000 : Int) = (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P03LogArgument / pow2z (1 : Int)) = N3.frac (75863799257350839694135582159264969921) (48013362750705746012730935016753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (48013362750705746012730935016753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48013362750705746012730935016753124999 rfl
  have hInt41 : (4 : Int) * 48013362750705746012730935016753125000 < (75863799257350839694135582159264969921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35537946769229535031483006410782409762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75863799257350839694135582159264969921 : Int) - (Nat.log2 24006681375352873006365467508376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G036082P03LogDown_exact : rdn (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK) = q11EdgeS001G036082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogArgument = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := rfl
  have hInt10 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75863799257350839694135582159264969921 : Int) * 1 * (96026725501411492025461870033506250000 : Int) = (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK) = N3.frac (75863799257350839694135582159264969921) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96026725501411492025461870033506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868644942073 : Int) * 96026725501411492025461870033506250000 ≤ (75863799257350839694135582159264969921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88064315425620364849520857200931875696 rfl
  have hInt18 : (75863799257350839694135582159264969921 : Int) * 1099511627776 < ((868644942073 : Int)+1) * 96026725501411492025461870033506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7962410075791127175941012832574374303 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK)) = N3.frac (868644942073) 1099511627776 := root129_rdn_cert (868644942073 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P03LogDown = N3.frac (868644942073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868644942073 : Int) * 1099511627776 = (868644942073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK)) = q11EdgeS001G036082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P03LogUp_exact : rup (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK) = q11EdgeS001G036082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogArgument = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := rfl
  have hInt10 : (24006681375352873006365467508376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75863799257350839694135582159264969921 : Int) * 1 * (96026725501411492025461870033506250000 : Int) = (75863799257350839694135582159264969921 : Int) * 24006681375352873006365467508376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK) = N3.frac (75863799257350839694135582159264969921) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96026725501411492025461870033506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868644942074 : Int)-1) * 96026725501411492025461870033506250000 < (75863799257350839694135582159264969921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88064315425620364849520857200931875695 rfl
  have hInt18 : (75863799257350839694135582159264969921 : Int) * 1099511627776 ≤ (868644942074 : Int) * 96026725501411492025461870033506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7962410075791127175941012832574374304 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK)) = N3.frac (868644942074) 1099511627776 := root129_rup_cert (868644942074 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P03LogUp = N3.frac (434322471037) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868644942074 : Int) * 549755813888 = (434322471037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P03LogArgument / pow2z q11EdgeS001G036082P03LogK)) = q11EdgeS001G036082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P03LogY_exact : logCoordinate q11EdgeS001G036082P03LogDown = q11EdgeS001G036082P03LogY := by
  have hBridge1 : q11EdgeS001G036082P03LogDown = N3.frac (868644942073) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((868644942073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230866685703 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P03LogDown - (1 : Rat)) = N3.frac (-230866685703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((868644942073 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968156569849 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P03LogDown + (1 : Rat)) = N3.frac (1968156569849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230866685703 : Int) * 1099511627776 * (1968156569849 : Int) = (-230866685703 : Int) * 1099511627776 * (1968156569849 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P03LogDown - (1 : Rat)) / (q11EdgeS001G036082P03LogDown + (1 : Rat))) = N3.frac (-230866685703) (1968156569849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P03LogDown = ((q11EdgeS001G036082P03LogDown - (1 : Rat)) / (q11EdgeS001G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P03LogDown = N3.frac (-230866685703) (1968156569849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt23 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230866685703 : Int) * 1968156569849 = (-230866685703 : Int) * 1968156569849 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P03LogDown = q11EdgeS001G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P03LogH0 : Rat := ((337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252 : Rat) / 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385)
def q11EdgeS001G036082P03LogH1 : Rat := ((87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089 : Rat) / 260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155)
def q11EdgeS001G036082P03LogH2 : Rat := ((4520035424913146309617657625530291177262428228600433001146985561771761056352 : Rat) / 22377862192532422320631927021427983379228444667103059858568659035346759834385)
def q11EdgeS001G036082P03LogH3 : Rat := ((166842269307955010816518753742046921807262316029655 : Rat) / 1155391856502532237450885792277266721408565705631277)
def q11EdgeS001G036082P03LogH4 : Rat := ((43089737956944987836148692 : Rat) / 383490388060538379972397299)
def q11EdgeS001G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P03LogP1 : Rat := ((53299426567487784604209 : Rat) / 3873640283439781615882801)
def q11EdgeS001G036082P03LogP2 : Rat := ((2840828872423022684874339443061109330780515681 : Rat) / 15005089045487431655206308990613853524786567605601)
def q11EdgeS001G036082P03LogP3 : Rat := ((151414549876510021539795400643228132665628489040166747829505503101329 : Rat) / 58124317383201096936706303951760995790203752382085869762515997494407168401)
def q11EdgeS001G036082P03LogP4 : Rat := ((8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761 : Rat) / 225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201)
def q11EdgeS001G036082P03LogP5 : Rat := ((430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049 : Rat) / 872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001)
def q11EdgeS001G036082P03LogP6 : Rat := ((22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241 : Rat) / 3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801)
theorem q11EdgeS001G036082P03LogH6_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 6 0 = q11EdgeS001G036082P03LogH6 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P03LogH5_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 5 1 = q11EdgeS001G036082P03LogH5 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3873640283439781615882801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH6)) = q11EdgeS001G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 5 0 q11EdgeS001G036082P03LogH6 q11EdgeS001G036082P03LogH5 q11EdgeS001G036082P03LogH6_exact hBridge32
theorem q11EdgeS001G036082P03LogH4_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 4 2 = q11EdgeS001G036082P03LogH4 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH4 = N3.frac (43089737956944987836148692) (383490388060538379972397299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42610043117837597774710811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (1 : Int) * (42610043117837597774710811 : Int) = (53299426567487784604209 : Int) * 3873640283439781615882801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH5) = N3.frac (53299426567487784604209) (42610043117837597774710811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42610043117837597774710811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383490388060538379972397299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42610043117837597774710811 + (53299426567487784604209 : Int) * 9) * (383490388060538379972397299 : Int) = (43089737956944987836148692 : Int) * 9 * 42610043117837597774710811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH5)) = N3.frac (43089737956944987836148692) (383490388060538379972397299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383490388060538379972397299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383490388060538379972397299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43089737956944987836148692 : Int) * 383490388060538379972397299 = (43089737956944987836148692 : Int) * 383490388060538379972397299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH5)) = q11EdgeS001G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 4 1 q11EdgeS001G036082P03LogH5 q11EdgeS001G036082P03LogH4 q11EdgeS001G036082P03LogH5_exact hBridge32
theorem q11EdgeS001G036082P03LogH3_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 3 3 = q11EdgeS001G036082P03LogH3 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH3 = N3.frac (166842269307955010816518753742046921807262316029655) (1155391856502532237450885792277266721408565705631277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH4 = N3.frac (43089737956944987836148692) (383490388060538379972397299) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383490388060538379972397299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165055979500361748207269398896752388772652243661611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (43089737956944987836148692 : Int) * (165055979500361748207269398896752388772652243661611 : Int) = (255184258227608944178479263613504719230010338292 : Int) * 3873640283439781615882801 * 383490388060538379972397299 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH4) = N3.frac (255184258227608944178479263613504719230010338292) (165055979500361748207269398896752388772652243661611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165055979500361748207269398896752388772652243661611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1155391856502532237450885792277266721408565705631277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165055979500361748207269398896752388772652243661611 + (255184258227608944178479263613504719230010338292 : Int) * 7) * (1155391856502532237450885792277266721408565705631277 : Int) = (166842269307955010816518753742046921807262316029655 : Int) * 7 * 165055979500361748207269398896752388772652243661611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH4)) = N3.frac (166842269307955010816518753742046921807262316029655) (1155391856502532237450885792277266721408565705631277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1155391856502532237450885792277266721408565705631277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1155391856502532237450885792277266721408565705631277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166842269307955010816518753742046921807262316029655 : Int) * 1155391856502532237450885792277266721408565705631277 = (166842269307955010816518753742046921807262316029655 : Int) * 1155391856502532237450885792277266721408565705631277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH4)) = q11EdgeS001G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 3 2 q11EdgeS001G036082P03LogH4 q11EdgeS001G036082P03LogH3 q11EdgeS001G036082P03LogH4_exact hBridge32
theorem q11EdgeS001G036082P03LogH2_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 2 4 = q11EdgeS001G036082P03LogH2 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH2 = N3.frac (4520035424913146309617657625530291177262428228600433001146985561771761056352) (22377862192532422320631927021427983379228444667103059858568659035346759834385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH3 = N3.frac (166842269307955010816518753742046921807262316029655) (1155391856502532237450885792277266721408565705631277) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1155391856502532237450885792277266721408565705631277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4475572438506484464126385404285596675845688933420611971713731807069351966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (166842269307955010816518753742046921807262316029655 : Int) * (4475572438506484464126385404285596675845688933420611971713731807069351966877 : Int) = (8892597281332369098254444248938900283347859035964205886650750940481817895 : Int) * 3873640283439781615882801 * 1155391856502532237450885792277266721408565705631277 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH3) = N3.frac (8892597281332369098254444248938900283347859035964205886650750940481817895) (4475572438506484464126385404285596675845688933420611971713731807069351966877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4475572438506484464126385404285596675845688933420611971713731807069351966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22377862192532422320631927021427983379228444667103059858568659035346759834385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4475572438506484464126385404285596675845688933420611971713731807069351966877 + (8892597281332369098254444248938900283347859035964205886650750940481817895 : Int) * 5) * (22377862192532422320631927021427983379228444667103059858568659035346759834385 : Int) = (4520035424913146309617657625530291177262428228600433001146985561771761056352 : Int) * 5 * 4475572438506484464126385404285596675845688933420611971713731807069351966877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH3)) = N3.frac (4520035424913146309617657625530291177262428228600433001146985561771761056352) (22377862192532422320631927021427983379228444667103059858568659035346759834385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22377862192532422320631927021427983379228444667103059858568659035346759834385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22377862192532422320631927021427983379228444667103059858568659035346759834385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4520035424913146309617657625530291177262428228600433001146985561771761056352 : Int) * 22377862192532422320631927021427983379228444667103059858568659035346759834385 = (4520035424913146309617657625530291177262428228600433001146985561771761056352 : Int) * 22377862192532422320631927021427983379228444667103059858568659035346759834385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH3)) = q11EdgeS001G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 2 3 q11EdgeS001G036082P03LogH3 q11EdgeS001G036082P03LogH2 q11EdgeS001G036082P03LogH3_exact hBridge32
theorem q11EdgeS001G036082P03LogH1_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 1 5 = q11EdgeS001G036082P03LogH1 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH1 = N3.frac (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089) (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH2 = N3.frac (4520035424913146309617657625530291177262428228600433001146985561771761056352) (22377862192532422320631927021427983379228444667103059858568659035346759834385) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22377862192532422320631927021427983379228444667103059858568659035346759834385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (4520035424913146309617657625530291177262428228600433001146985561771761056352 : Int) * (86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385 : Int) = (240915296212601687773145306669337097131613737274038146142651314908533725232586048891249580065385568 : Int) * 3873640283439781615882801 * 22377862192532422320631927021427983379228444667103059858568659035346759834385 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH2) = N3.frac (240915296212601687773145306669337097131613737274038146142651314908533725232586048891249580065385568) (86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385 + (240915296212601687773145306669337097131613737274038146142651314908533725232586048891249580065385568 : Int) * 3) * (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 : Int) = (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089 : Int) * 3 * 86683788446257665279802723275579012244355692665080825585514811577217374573153555421001122760329912385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH2)) = N3.frac (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089) (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089 : Int) * 260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 = (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089 : Int) * 260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH2)) = q11EdgeS001G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 1 4 q11EdgeS001G036082P03LogH2 q11EdgeS001G036082P03LogH1 q11EdgeS001G036082P03LogH2_exact hBridge32
theorem q11EdgeS001G036082P03LogH0_exact : hsum (q11EdgeS001G036082P03LogY ^ 2) 0 6 = q11EdgeS001G036082P03LogH0 := by
  have hBridge1 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt2 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge6 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge8 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P03LogH0 = N3.frac (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252) (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P03LogH1 = N3.frac (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089) (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155) := rfl
  have hInt19 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53299426567487784604209 : Int) * (87406534334895470343122159195587023535750533876902940023942765521942975748851313567674871500526069089 : Int) * (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) = (1552906052767120289643331057871460363750131061899278837040482733224662149983717422610699573949482786736534376669621484731867 : Int) * 3873640283439781615882801 * 260051365338772995839408169826737036733067077995242476756544434731652123719460666263003368280989737155 := rfl
  have hBridge23 : ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH1) = N3.frac (1552906052767120289643331057871460363750131061899278837040482733224662149983717422610699573949482786736534376669621484731867) (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 + (1552906052767120289643331057871460363750131061899278837040482733224662149983717422610699573949482786736534376669621484731867 : Int) * 1) * (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) = (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252 : Int) * 1 * 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH1)) = N3.frac (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252) (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252 : Int) * 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 = (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252 : Int) * 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P03LogY ^ 2) * q11EdgeS001G036082P03LogH1)) = q11EdgeS001G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 0 5 q11EdgeS001G036082P03LogH1 q11EdgeS001G036082P03LogH0 q11EdgeS001G036082P03LogH1_exact hBridge32
theorem q11EdgeS001G036082P03LogP0_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P03LogP0 := by
  have hBridge1 : q11EdgeS001G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P03LogP1_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P03LogP1 := by
  have hBridge1 : q11EdgeS001G036082P03LogP1 = N3.frac (53299426567487784604209) (3873640283439781615882801) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53299426567487784604209 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP0 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53299426567487784604209 : Int) * 3873640283439781615882801 = (53299426567487784604209 : Int) * 3873640283439781615882801 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP0 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 0 q11EdgeS001G036082P03LogP0 q11EdgeS001G036082P03LogP1 q11EdgeS001G036082P03LogP0_exact hBridge19
theorem q11EdgeS001G036082P03LogP2_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P03LogP2 := by
  have hBridge1 : q11EdgeS001G036082P03LogP2 = N3.frac (2840828872423022684874339443061109330780515681) (15005089045487431655206308990613853524786567605601) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP1 = N3.frac (53299426567487784604209) (3873640283439781615882801) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15005089045487431655206308990613853524786567605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53299426567487784604209 : Int) * (53299426567487784604209 : Int) * (15005089045487431655206308990613853524786567605601 : Int) = (2840828872423022684874339443061109330780515681 : Int) * 3873640283439781615882801 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP1 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (2840828872423022684874339443061109330780515681) (15005089045487431655206308990613853524786567605601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15005089045487431655206308990613853524786567605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15005089045487431655206308990613853524786567605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2840828872423022684874339443061109330780515681 : Int) * 15005089045487431655206308990613853524786567605601 = (2840828872423022684874339443061109330780515681 : Int) * 15005089045487431655206308990613853524786567605601 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP1 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 1 q11EdgeS001G036082P03LogP1 q11EdgeS001G036082P03LogP2 q11EdgeS001G036082P03LogP1_exact hBridge19
theorem q11EdgeS001G036082P03LogP3_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P03LogP3 := by
  have hBridge1 : q11EdgeS001G036082P03LogP3 = N3.frac (151414549876510021539795400643228132665628489040166747829505503101329) (58124317383201096936706303951760995790203752382085869762515997494407168401) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP2 = N3.frac (2840828872423022684874339443061109330780515681) (15005089045487431655206308990613853524786567605601) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (15005089045487431655206308990613853524786567605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58124317383201096936706303951760995790203752382085869762515997494407168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2840828872423022684874339443061109330780515681 : Int) * (53299426567487784604209 : Int) * (58124317383201096936706303951760995790203752382085869762515997494407168401 : Int) = (151414549876510021539795400643228132665628489040166747829505503101329 : Int) * 15005089045487431655206308990613853524786567605601 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP2 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (151414549876510021539795400643228132665628489040166747829505503101329) (58124317383201096936706303951760995790203752382085869762515997494407168401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58124317383201096936706303951760995790203752382085869762515997494407168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58124317383201096936706303951760995790203752382085869762515997494407168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151414549876510021539795400643228132665628489040166747829505503101329 : Int) * 58124317383201096936706303951760995790203752382085869762515997494407168401 = (151414549876510021539795400643228132665628489040166747829505503101329 : Int) * 58124317383201096936706303951760995790203752382085869762515997494407168401 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP2 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 2 q11EdgeS001G036082P03LogP2 q11EdgeS001G036082P03LogP3 q11EdgeS001G036082P03LogP2_exact hBridge19
theorem q11EdgeS001G036082P03LogP4_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P03LogP4 := by
  have hBridge1 : q11EdgeS001G036082P03LogP4 = N3.frac (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761) (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP3 = N3.frac (151414549876510021539795400643228132665628489040166747829505503101329) (58124317383201096936706303951760995790203752382085869762515997494407168401) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (58124317383201096936706303951760995790203752382085869762515997494407168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151414549876510021539795400643228132665628489040166747829505503101329 : Int) * (53299426567487784604209 : Int) * (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 : Int) = (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761 : Int) * 58124317383201096936706303951760995790203752382085869762515997494407168401 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP3 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761) (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761 : Int) * 225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 = (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761 : Int) * 225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP3 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 3 q11EdgeS001G036082P03LogP3 q11EdgeS001G036082P03LogP4 q11EdgeS001G036082P03LogP3_exact hBridge19
theorem q11EdgeS001G036082P03LogP5_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P03LogP5 := by
  have hBridge1 : q11EdgeS001G036082P03LogP5 = N3.frac (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049) (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP4 = N3.frac (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761) (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8070308682392262497582910555471093587085795235207929626038627629865053847250012188286893761 : Int) * (53299426567487784604209 : Int) * (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 : Int) = (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049 : Int) * 225152697263006922804682398118387044790534266662547598923415095005759414475723520574028890286571201 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP4 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049) (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049 : Int) * 872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 = (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049 : Int) * 872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP4 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 4 q11EdgeS001G036082P03LogP4 q11EdgeS001G036082P03LogP5 q11EdgeS001G036082P03LogP4_exact hBridge19
theorem q11EdgeS001G036082P03LogP6_exact : (q11EdgeS001G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P03LogP6 := by
  have hBridge1 : q11EdgeS001G036082P03LogP6 = N3.frac (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241) (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801) := rfl
  have hBridge2 : q11EdgeS001G036082P03LogP5 = N3.frac (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049) (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001) := rfl
  have hBridge3 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hInt4 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge8 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge10 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge9.trans hBridge8
  have hInt11 : (872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430142824994125493205393522195128246580526678392680580781681522477905271009982116558413591481283896945951416440049 : Int) * (53299426567487784604209 : Int) * (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 : Int) = (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241 : Int) * 872160558043105478906785368936130788751412473930277044628492428157457219593857033751905078049964970254449256962144957814001 * 3873640283439781615882801 := rfl
  have hBridge15 : (q11EdgeS001G036082P03LogP5 * (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241) (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241 : Int) * 3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 = (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241 : Int) * 3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 := rfl
  have hBridge19 : (q11EdgeS001G036082P03LogP5 * (q11EdgeS001G036082P03LogY ^ 2)) = q11EdgeS001G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03LogY ^ 2) 5 q11EdgeS001G036082P03LogP5 q11EdgeS001G036082P03LogP6 q11EdgeS001G036082P03LogP5_exact hBridge19
def q11EdgeS001G036082P03LogPositive : QI := ⟨((1265106254057 : Rat) / 1099511627776), ((1265106254063 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P03LogPositive_exact : logPos q11EdgeS001G036082P03LogArgument q11EdgeS001G036082P03LogK = q11EdgeS001G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P03LogArgument q11EdgeS001G036082P03LogK q11EdgeS001G036082P03LogDown q11EdgeS001G036082P03LogUp q11EdgeS001G036082P03LogY q11EdgeS001G036082P03LogH0 q11EdgeS001G036082P03LogP6 q11EdgeS001G036082P03LogPositive
    q11EdgeS001G036082P03LogDown_exact q11EdgeS001G036082P03LogUp_exact q11EdgeS001G036082P03LogY_exact q11EdgeS001G036082P03LogH0_exact q11EdgeS001G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03LogDown = N3.frac (868644942073) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P03LogUp = N3.frac (434322471037) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P03LogY = N3.frac (-230866685703) (1968156569849) := rfl
  have hBridge7 : q11EdgeS001G036082P03LogH0 = N3.frac (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252) (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385) := rfl
  have hBridge8 : q11EdgeS001G036082P03LogP6 = N3.frac (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241) (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (868644942073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868644942072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968156569849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968156569848 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230866685703 : Int) * 1 < (0 : Int) * 1968156569849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230866685702 rfl
  have hBridge16 : q11EdgeS001G036082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P03LogY) = N3.frac (230866685703) (1968156569849) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230866685703) (1968156569849))
  have hInt18 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230866685703 : Int) * (337334720899362729668755698098281814033043933525055941019010067573845691693618675417094154623185996334699498307095430243122252 : Int) * (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) = (-77879348986582400803428775051946382364687448657519914810728702818763825047251300508249448628949565812313979068615981268766465829889563156 : Int) * 1968156569849 * 335781814846595609379112367040410353669293802463156662181969584840621029543634957994483455049236513547962963930425808758390385 := rfl
  have hBridge22 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0) = N3.frac (-77879348986582400803428775051946382364687448657519914810728702818763825047251300508249448628949565812313979068615981268766465829889563156) (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77879348986582400803428775051946382364687448657519914810728702818763825047251300508249448628949565812313979068615981268766465829889563156 : Int) * (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) = (-155758697973164801606857550103892764729374897315039829621457405637527650094502601016498897257899131624627958137231962537532931659779126312 : Int) * 1 * 660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) = N3.frac (-155758697973164801606857550103892764729374897315039829621457405637527650094502601016498897257899131624627958137231962537532931659779126312) (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6649291543102615228800007330943600078328697828097570386093046507102206051407209213843747524720192291099679694602731325214657238857270054033182679692309425153049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230866685703 : Int) * (22926365914306140979126630141029992421734293635801382569126684895471024645458149305055398993585041699099957368198974288914935237241566241 : Int) * (6649291543102615228800007330943600078328697828097570386093046507102206051407209213843747524720192291099679694602731325214657238857270054033182679692309425153049 : Int) = (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 1968156569849 * 3378436271263093213036772987075999141357526092775513701179855358753477733013377259680497619623802303321261601867498695541610056909269760294772896801 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) = N3.frac (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423) (6649291543102615228800007330943600078328697828097570386093046507102206051407209213843747524720192291099679694602731325214657238857270054033182679692309425153049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968156569849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230866685703 : Int) * (-230866685703 : Int) * (3873640283439781615882801 : Int) = (53299426567487784604209 : Int) * 1968156569849 * 1968156569849 := rfl
  have hBridge37 : (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) = N3.frac (53299426567487784604209) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P03LogY ^ 2) = (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogY) := pow_two q11EdgeS001G036082P03LogY
  have hBridge39 : (q11EdgeS001G036082P03LogY ^ 2) = N3.frac (53299426567487784604209) (3873640283439781615882801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3873640283439781615882801 - (53299426567487784604209 : Int) * 1) * (3873640283439781615882801 : Int) = (3820340856872293831278592 : Int) * 1 * 3873640283439781615882801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2)) = N3.frac (3820340856872293831278592) (3873640283439781615882801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6649291543102615228800007330943600078328697828097570386093046507102206051407209213843747524720192291099679694602731325214657238857270054033182679692309425153049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3873640283439781615882801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6557800490657057187061370535964798758291845799138507498726984734836367248175588659891282604103894470551062275969529805501597392107210967278624344679981785284608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3820340856872293831278592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 3873640283439781615882801 * (6557800490657057187061370535964798758291845799138507498726984734836367248175588659891282604103894470551062275969529805501597392107210967278624344679981785284608 : Int) = (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 6649291543102615228800007330943600078328697828097570386093046507102206051407209213843747524720192291099679694602731325214657238857270054033182679692309425153049 * (3820340856872293831278592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))) = N3.frac (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423) (6557800490657057187061370535964798758291845799138507498726984734836367248175588659891282604103894470551062275969529805501597392107210967278624344679981785284608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6557800490657057187061370535964798758291845799138507498726984734836367248175588659891282604103894470551062275969529805501597392107210967278624344679981785284608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * (3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 : Int) = (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 1 * 6557800490657057187061370535964798758291845799138507498726984734836367248175588659891282604103894470551062275969529805501597392107210967278624344679981785284608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2)))) = N3.frac (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423) (3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G036082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G036082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((434322471037 : Int) * 1099511627776 - (868644942073 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868644942073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (868644942073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (868644942073 : Int) = (1 : Int) * 1099511627776 * (868644942073 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) / q11EdgeS001G036082P03LogDown) = N3.frac (1) (868644942073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155758697973164801606857550103892764729374897315039829621457405637527650094502601016498897257899131624627958137231962537532931659779126312 : Int) * 3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 - (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865) * (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) = (-297525658842094396938726951714943687215161293618154708600965638967021754150927715426326624245675558572977542025440845528946574641160921043645006776152918643439207 : Int) * 660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 * 3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) = N3.frac (-297525658842094396938726951714943687215161293618154708600965638967021754150927715426326624245675558572977542025440845528946574641160921043645006776152918643439207) (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-297525658842094396938726951714943687215161293618154708600965638967021754150927715426326624245675558572977542025440845528946574641160921043645006776152918643439207 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) * (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Int) = (138521184506962603578813184059662483551292343414466755869504258714351085208038747375238300761897074399393557153109961442255585366083474850737194763459020839414016496356319935561 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogK : Rat) * L2.lo)) = N3.frac (138521184506962603578813184059662483551292343414466755869504258714351085208038747375238300761897074399393557153109961442255585366083474850737194763459020839414016496356319935561) (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155758697973164801606857550103892764729374897315039829621457405637527650094502601016498897257899131624627958137231962537532931659779126312 : Int) * 3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 + (5292934113850088080750836404206697825125002994993270938119433032953026454966353562050272668455260335148258955704691644325902270318848414048402152423 : Int) * 660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865) * (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) = (-297525658838018837671062383892765543183922136292808456294820820344669790715553885056002532002896848618266991567376686133053962075029976295499493497335648986073497 : Int) * 660871184926147636690817688942589125647142241174080603440777317954763274865535468797427757154287515910882604030598170851895281740062501865 * 3278900245328528593530685267982399379145922899569253749363492367418183624087794329945641302051947235275531137984764902750798696053605483639312172339990892642304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) = N3.frac (-297525658838018837671062383892765543183922136292808456294820820344669790715553885056002532002896848618266991567376686133053962075029976295499493497335648986073497) (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868644942073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-297525658838018837671062383892765543183922136292808456294820820344669790715553885056002532002896848618266991567376686133053962075029976295499493497335648986073497 : Int) * 868644942073 + (1 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) * (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) = (-297525658836565566566485578888039910345518695081303964384828976077330995884995522497042233181258202517326040574983306070432912768341305219818072995060518614469017 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 * 868644942073 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) / q11EdgeS001G036082P03LogDown)) = N3.frac (-297525658836565566566485578888039910345518695081303964384828976077330995884995522497042233181258202517326040574983306070432912768341305219818072995060518614469017) (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-297525658836565566566485578888039910345518695081303964384828976077330995884995522497042233181258202517326040574983306070432912768341305219818072995060518614469017 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040) * (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Int) = (138521184507489873931631303682446787587114375026214229751996231019873916519545217297513499932483179525746787176783737957231688276036390500050649274820493565413129614785674888119 : Int) * 1262376594451483508509313828173223760971180316334162693504944561456000695273800817029071901289999685581079488124134487559057497980638111201135186350896493667287040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) / q11EdgeS001G036082P03LogDown)) + ((q11EdgeS001G036082P03LogK : Rat) * L2.hi)) = N3.frac (138521184507489873931631303682446787587114375026214229751996231019873916519545217297513499932483179525746787176783737957231688276036390500050649274820493565413129614785674888119) (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265106254057 : Int) * 120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 ≤ (138521184506962603578813184059662483551292343414466755869504258714351085208038747375238300761897074399393557153109961442255585366083474850737194763459020839414016496356319935561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109758484035888197344482735326102069571038708046494796932318706309528173935811936828025989976621213802539328120057722280844436031071589590155348545989521370853705253714537742336 rfl
  have hInt115 : (138521184506962603578813184059662483551292343414466755869504258714351085208038747375238300761897074399393557153109961442255585366083474850737194763459020839414016496356319935561 : Int) * 1099511627776 < ((1265106254057 : Int)+1) * 120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10631129540188644821398786678332874674412295632224026834861217840557341589414734107516297972940828966042013444515039975687994425150764459635528448228970533146294746285462257663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogK : Rat) * L2.lo))) = N3.frac (1265106254057) 1099511627776 := root129_rdn_cert (1265106254057 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265106254063 : Int)-1) * 120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 < (138521184507489873931631303682446787587114375026214229751996231019873916519545217297513499932483179525746787176783737957231688276036390500050649274820493565413129614785674888119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87550300060580521830132353073895540019577542047695694994538935605840259306067023636048097673309098044541651883809263261402920843820165985984526470809962627469233602448372793343 rfl
  have hInt119 : (138521184507489873931631303682446787587114375026214229751996231019873916519545217297513499932483179525746787176783737957231688276036390500050649274820493565413129614785674888119 : Int) * 1099511627776 ≤ (1265106254063 : Int) * 120389613576076842165881522004434944245451003678718823767179924150085515525226670935542287949562042768581341564572762256532430456222354049790876994218491904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32839313515496320335749168930539404225873461631023128772640988544245256219159647299494190276252944724039689680763498995129509612402188063806350523408529276530766397551627206656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) / q11EdgeS001G036082P03LogDown)) + ((q11EdgeS001G036082P03LogK : Rat) * L2.hi))) = N3.frac (1265106254063) 1099511627776 := root129_rup_cert (1265106254063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P03LogPositive.lo = N3.frac (1265106254057) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G036082P03LogPositive.hi = N3.frac (1265106254063) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265106254057 : Int) * 1099511627776 = (1265106254057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogK : Rat) * L2.lo))) = q11EdgeS001G036082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265106254063 : Int) * 1099511627776 = (1265106254063 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P03LogY * q11EdgeS001G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P03LogY) * q11EdgeS001G036082P03LogP6) / ((1 : Rat) - (q11EdgeS001G036082P03LogY ^ 2))))) + ((q11EdgeS001G036082P03LogUp - q11EdgeS001G036082P03LogDown) / q11EdgeS001G036082P03LogDown)) + ((q11EdgeS001G036082P03LogK : Rat) * L2.hi))) = q11EdgeS001G036082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P03LogValue : QI := ⟨((1265106254057 : Rat) / 1099511627776), ((1265106254063 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P03LogValue_exact : logI q11EdgeS001G036082P03LogArgument = q11EdgeS001G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P03LogArgument q11EdgeS001G036082P03LogK q11EdgeS001G036082P03LogPositive q11EdgeS001G036082P03LogValue q11EdgeS001G036082P03LogK_exact q11EdgeS001G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03LogArgument = N3.frac (75863799257350839694135582159264969921) (24006681375352873006365467508376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24006681375352873006365467508376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24006681375352873006365467508376562499 rfl
  have hInt7 : (0 : Int) * 24006681375352873006365467508376562500 < (75863799257350839694135582159264969921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75863799257350839694135582159264969920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P03LogPositive.lo = N3.frac (1265106254057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082P03LogPositive.hi = N3.frac (1265106254063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082P03LogValue.lo = N3.frac (1265106254057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082P03LogValue.hi = N3.frac (1265106254063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265106254057 : Int) * 1099511627776 = (1265106254057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082P03LogPositive.lo = q11EdgeS001G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265106254063 : Int) * 1099511627776 = (1265106254063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082P03LogPositive.hi = q11EdgeS001G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P03AtanMagnitude : Rat := ((8685180956553847839 : Rat) / 656834080468750000)
def q11EdgeS001G036082P03AtanReduced : Rat := ((656834080468750000 : Rat) / 8685180956553847839)
def q11EdgeS001G036082P03AtanRatio : Rat := ((656834080468750000 : Rat) / 8685180956553847839)
def q11EdgeS001G036082P03AtanDown : Rat := ((2598523539 : Rat) / 34359738368)
def q11EdgeS001G036082P03AtanUp : Rat := ((83152753249 : Rat) / 1099511627776)
def q11EdgeS001G036082P03AtanIndex : Nat := 0
theorem q11EdgeS001G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P03AtanArgument = q11EdgeS001G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P03AtanArgument = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (656834080468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656834080468749999 rfl
  have hInt5 : (0 : Int) * 656834080468750000 ≤ (8685180956553847839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8685180956553847839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P03AtanMagnitude = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hInt8 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8685180956553847839 : Int) * 656834080468750000 = (8685180956553847839 : Int) * 656834080468750000 := rfl
  have hBridge11 : q11EdgeS001G036082P03AtanArgument = q11EdgeS001G036082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P03AtanMagnitude = q11EdgeS001G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P03AtanMagnitude = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (656834080468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656834080468749999 rfl
  have hInt5 : (1 : Int) * 656834080468750000 < (8685180956553847839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8028346876085097838 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (656834080468750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 656834080468750000 * (8685180956553847839 : Int) = (656834080468750000 : Int) * 1 * (8685180956553847839 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P03AtanMagnitude) = N3.frac (656834080468750000) (8685180956553847839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P03AtanReduced = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hInt14 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (656834080468750000 : Int) * 8685180956553847839 = (656834080468750000 : Int) * 8685180956553847839 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P03AtanMagnitude) = q11EdgeS001G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P03AtanIndex_exact : atIdx q11EdgeS001G036082P03AtanReduced = q11EdgeS001G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P03AtanReduced = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8685180956553847839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8685180956553847838 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (656834080468750000 : Int) * 8 < (1 : Int) * 8685180956553847839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430508312803847838 rfl
  have hBridge13 : q11EdgeS001G036082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P03AtanIndex]
theorem q11EdgeS001G036082P03AtanRatio_exact : (q11EdgeS001G036082P03AtanReduced - (q11EdgeS001G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P03AtanReduced * ((q11EdgeS001G036082P03AtanIndex : Rat) / 4)) = q11EdgeS001G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P03AtanReduced = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((656834080468750000 : Int) * 1 - (0 : Int) * 8685180956553847839) * (8685180956553847839 : Int) = (656834080468750000 : Int) * 8685180956553847839 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P03AtanReduced - ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (656834080468750000) (8685180956553847839) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (656834080468750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8685180956553847839 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P03AtanReduced * ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P03AtanReduced * ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (656834080468750000 : Int) * 1 * (8685180956553847839 : Int) = (656834080468750000 : Int) * 8685180956553847839 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P03AtanReduced - ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P03AtanReduced * ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (656834080468750000) (8685180956553847839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P03AtanRatio = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hInt35 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8685180956553847839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (656834080468750000 : Int) * 8685180956553847839 = (656834080468750000 : Int) * 8685180956553847839 := rfl
  have hBridge38 : ((q11EdgeS001G036082P03AtanReduced - ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P03AtanReduced * ((q11EdgeS001G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P03AtanDown_exact : rdn q11EdgeS001G036082P03AtanRatio = q11EdgeS001G036082P03AtanDown := by
  have hBridge1 : q11EdgeS001G036082P03AtanRatio = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hInt2 : 0 < (8685180956553847839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83152753248 : Int) * 8685180956553847839 ≤ (656834080468750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396763818694968928 rfl
  have hInt4 : (656834080468750000 : Int) * 1099511627776 < ((83152753248 : Int)+1) * 8685180956553847839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8288417137858878910 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P03AtanRatio) = N3.frac (83152753248) 1099511627776 := root129_rdn_cert (83152753248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83152753248 : Int) * 34359738368 = (2598523539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P03AtanRatio) = q11EdgeS001G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P03AtanUp_exact : rup q11EdgeS001G036082P03AtanRatio = q11EdgeS001G036082P03AtanUp := by
  have hBridge1 : q11EdgeS001G036082P03AtanRatio = N3.frac (656834080468750000) (8685180956553847839) := rfl
  have hInt2 : 0 < (8685180956553847839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83152753249 : Int)-1) * 8685180956553847839 < (656834080468750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396763818694968927 rfl
  have hInt4 : (656834080468750000 : Int) * 1099511627776 ≤ (83152753249 : Int) * 8685180956553847839 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8288417137858878911 rfl
  have hBridge5 : (rup q11EdgeS001G036082P03AtanRatio) = N3.frac (83152753249) 1099511627776 := root129_rup_cert (83152753249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P03AtanUp = N3.frac (83152753249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83152753249 : Int) * 1099511627776 = (83152753249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P03AtanRatio) = q11EdgeS001G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P03AtanH0 : Rat := ((881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533 : Rat) / (385 * 2 ^ 350))
def q11EdgeS001G036082P03AtanH1 : Rat := ((745371326018712930193333548787031030944874634634409121146219401136861957088704686398601 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS001G036082P03AtanH2 : Rat := ((126188517592292450489689274514618883162502880388757025220808360693 : Rat) / (385 * 2 ^ 210))
def q11EdgeS001G036082P03AtanH3 : Rat := ((15263878835383891566113332745190678177525111 : Rat) / (77 * 2 ^ 140))
def q11EdgeS001G036082P03AtanH4 : Rat := ((12925736906646890576975 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P03AtanP1 : Rat := ((6752324582737084521 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G036082P03AtanP2 : Rat := ((45593887270635542584863284035097799441 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G036082P03AtanP3 : Rat := ((307864725840055809518084570171178077503067167351123552761 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G036082P03AtanP4 : Rat := ((2078802556447421766839485875693654286865575295764148529705104013600659912481 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G036082P03AtanP5 : Rat := ((14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G036082P03AtanP6 : Rat := ((94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G036082P03AtanH6_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 6 0 = q11EdgeS001G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P03AtanH5_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 5 1 = q11EdgeS001G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6752324582737084521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH6)) = q11EdgeS001G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 5 0 q11EdgeS001G036082P03AtanH6 q11EdgeS001G036082P03AtanH5 q11EdgeS001G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ea1fea96253ce70 : q11EdgeS001G036082P03AtanH4 = N3.frac (12925736906646890576975) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanH4_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 4 2 = q11EdgeS001G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH4 = N3.frac (12925736906646890576975) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9ea1fea96253ce70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6752324582737084521 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6752324582737084521 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH5) = N3.frac (-6752324582737084521) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6752324582737084521 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12925736906646890576975 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH5)) = N3.frac (12925736906646890576975) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12925736906646890576975 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12925736906646890576975 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH5)) = q11EdgeS001G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 4 1 q11EdgeS001G036082P03AtanH5 q11EdgeS001G036082P03AtanH4 q11EdgeS001G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_557ed878e52116a1 : q11EdgeS001G036082P03AtanH3 = N3.frac (15263878835383891566113332745190678177525111) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanH3_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 3 3 = q11EdgeS001G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH3 = N3.frac (15263878835383891566113332745190678177525111) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_557ed878e52116a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH4 = N3.frac (12925736906646890576975) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9ea1fea96253ce70
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6752324582737084521 : Int) * (12925736906646890576975 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-9697641229415977670353366750724336833775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH4) = N3.frac (-9697641229415977670353366750724336833775) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-9697641229415977670353366750724336833775 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15263878835383891566113332745190678177525111 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH4)) = N3.frac (15263878835383891566113332745190678177525111) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15263878835383891566113332745190678177525111 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15263878835383891566113332745190678177525111 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH4)) = q11EdgeS001G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 3 2 q11EdgeS001G036082P03AtanH4 q11EdgeS001G036082P03AtanH3 q11EdgeS001G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9ead42ae7391906 : q11EdgeS001G036082P03AtanH2 = N3.frac (126188517592292450489689274514618883162502880388757025220808360693) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanH2_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 2 4 = q11EdgeS001G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH2 = N3.frac (126188517592292450489689274514618883162502880388757025220808360693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b9ead42ae7391906
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH3 = N3.frac (15263878835383891566113332745190678177525111) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_557ed878e52116a1
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6752324582737084521 : Int) * (15263878835383891566113332745190678177525111 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-103066664288082951248670508459421144233556253005724851406906831 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH3) = N3.frac (-103066664288082951248670508459421144233556253005724851406906831) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-103066664288082951248670508459421144233556253005724851406906831 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126188517592292450489689274514618883162502880388757025220808360693 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH3)) = N3.frac (126188517592292450489689274514618883162502880388757025220808360693) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126188517592292450489689274514618883162502880388757025220808360693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126188517592292450489689274514618883162502880388757025220808360693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH3)) = q11EdgeS001G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 2 3 q11EdgeS001G036082P03AtanH3 q11EdgeS001G036082P03AtanH2 q11EdgeS001G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c15f0309385820d0 : q11EdgeS001G036082P03AtanH1 = N3.frac (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanH1_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 1 5 = q11EdgeS001G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH1 = N3.frac (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c15f0309385820d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH2 = N3.frac (126188517592292450489689274514618883162502880388757025220808360693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_b9ead42ae7391906
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6752324582737084521 : Int) * (126188517592292450489689274514618883162502880388757025220808360693 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-852065829397587370219761780007916037483999466888198178576125537538730905100195133053 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH2) = N3.frac (-852065829397587370219761780007916037483999466888198178576125537538730905100195133053) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-852065829397587370219761780007916037483999466888198178576125537538730905100195133053 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH2)) = N3.frac (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH2)) = q11EdgeS001G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 1 4 q11EdgeS001G036082P03AtanH2 q11EdgeS001G036082P03AtanH1 q11EdgeS001G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_777911c103ae7968 : q11EdgeS001G036082P03AtanH0 = N3.frac (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanH0_exact : hsum (-q11EdgeS001G036082P03AtanDown ^ 2) 0 6 = q11EdgeS001G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge8 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (-6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P03AtanH0 = N3.frac (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_777911c103ae7968
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P03AtanH1 = N3.frac (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c15f0309385820d0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6752324582737084521 : Int) * (745371326018712930193333548787031030944874634634409121146219401136861957088704686398601 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-1677663042647831059117111330396008536415599526935442796411728911946614612479520186530575010331450011051707 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH1) = N3.frac (-1677663042647831059117111330396008536415599526935442796411728911946614612479520186530575010331450011051707) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-1677663042647831059117111330396008536415599526935442796411728911946614612479520186530575010331450011051707 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH1)) = N3.frac (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P03AtanDown ^ 2)) * q11EdgeS001G036082P03AtanH1)) = q11EdgeS001G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P03AtanDown ^ 2) 0 5 q11EdgeS001G036082P03AtanH1 q11EdgeS001G036082P03AtanH0 q11EdgeS001G036082P03AtanH1_exact hBridge33
theorem q11EdgeS001G036082P03AtanP0_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87ac02916d329b95 : q11EdgeS001G036082P03AtanP1 = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP1_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP1 = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_87ac02916d329b95
  have hBridge2 : q11EdgeS001G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP0 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6752324582737084521 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6752324582737084521 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP0 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 0 q11EdgeS001G036082P03AtanP0 q11EdgeS001G036082P03AtanP1 q11EdgeS001G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_641a5388d1b22bdd : q11EdgeS001G036082P03AtanP2 = N3.frac (45593887270635542584863284035097799441) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP2_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP2 = N3.frac (45593887270635542584863284035097799441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_641a5388d1b22bdd
  have hBridge2 : q11EdgeS001G036082P03AtanP1 = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_87ac02916d329b95
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6752324582737084521 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (45593887270635542584863284035097799441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP1 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (45593887270635542584863284035097799441) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45593887270635542584863284035097799441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (45593887270635542584863284035097799441 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP1 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 1 q11EdgeS001G036082P03AtanP1 q11EdgeS001G036082P03AtanP2 q11EdgeS001G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_334444dc81d48d3c : q11EdgeS001G036082P03AtanP3 = N3.frac (307864725840055809518084570171178077503067167351123552761) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP3_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP3 = N3.frac (307864725840055809518084570171178077503067167351123552761) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_334444dc81d48d3c
  have hBridge2 : q11EdgeS001G036082P03AtanP2 = N3.frac (45593887270635542584863284035097799441) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_641a5388d1b22bdd
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45593887270635542584863284035097799441 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (307864725840055809518084570171178077503067167351123552761 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP2 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (307864725840055809518084570171178077503067167351123552761) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307864725840055809518084570171178077503067167351123552761 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (307864725840055809518084570171178077503067167351123552761 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP2 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 2 q11EdgeS001G036082P03AtanP2 q11EdgeS001G036082P03AtanP3 q11EdgeS001G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c19fef27f739629e : q11EdgeS001G036082P03AtanP4 = N3.frac (2078802556447421766839485875693654286865575295764148529705104013600659912481) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP4_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP4 = N3.frac (2078802556447421766839485875693654286865575295764148529705104013600659912481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c19fef27f739629e
  have hBridge2 : q11EdgeS001G036082P03AtanP3 = N3.frac (307864725840055809518084570171178077503067167351123552761) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_334444dc81d48d3c
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307864725840055809518084570171178077503067167351123552761 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (2078802556447421766839485875693654286865575295764148529705104013600659912481 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP3 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (2078802556447421766839485875693654286865575295764148529705104013600659912481) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2078802556447421766839485875693654286865575295764148529705104013600659912481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (2078802556447421766839485875693654286865575295764148529705104013600659912481 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP3 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 3 q11EdgeS001G036082P03AtanP3 q11EdgeS001G036082P03AtanP4 q11EdgeS001G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f428b7cdec9ca22b : q11EdgeS001G036082P03AtanP5 = N3.frac (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP5_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP5 = N3.frac (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f428b7cdec9ca22b
  have hBridge2 : q11EdgeS001G036082P03AtanP4 = N3.frac (2078802556447421766839485875693654286865575295764148529705104013600659912481) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c19fef27f739629e
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2078802556447421766839485875693654286865575295764148529705104013600659912481 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP4 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP4 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 4 q11EdgeS001G036082P03AtanP4 q11EdgeS001G036082P03AtanP5 q11EdgeS001G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7d361a703bcd9f5 : q11EdgeS001G036082P03AtanP6 = N3.frac (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanP6_exact : (q11EdgeS001G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P03AtanP6 = N3.frac (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e7d361a703bcd9f5
  have hBridge2 : q11EdgeS001G036082P03AtanP5 = N3.frac (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f428b7cdec9ca22b
  have hBridge3 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2598523539 : Int) * (2598523539 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6752324582737084521 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P03AtanDown ^ 2) = (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanDown) := pow_two q11EdgeS001G036082P03AtanDown
  have hBridge10 : (q11EdgeS001G036082P03AtanDown ^ 2) = N3.frac (6752324582737084521) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14036749604556621773324756261383914273184026511934089749694681789893139121587444804816959806601 : Int) * (6752324582737084521 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P03AtanP5 * (q11EdgeS001G036082P03AtanDown ^ 2)) = N3.frac (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P03AtanP5 * (q11EdgeS001G036082P03AtanDown ^ 2)) = q11EdgeS001G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P03AtanDown ^ 2) 5 q11EdgeS001G036082P03AtanP5 q11EdgeS001G036082P03AtanP6 q11EdgeS001G036082P03AtanP5_exact hBridge19
def q11EdgeS001G036082P03AtanSeries : QI := ⟨((35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Rat) / (5005 * 2 ^ 455)), ((35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G036082P03AtanShifted : QI := ⟨((35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Rat) / (5005 * 2 ^ 455)), ((35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G036082P03AtanPositive : QI := ⟨((13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Rat) / (95462799072265625 * 2 ^ 455)), ((13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS001G036082P03AtanValue : QI := ⟨((1644114060223 : Rat) / 1099511627776), ((1644114060225 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1d961c82c219728a : q11EdgeS001G036082P03AtanSeries.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_403f3463b1228475 : q11EdgeS001G036082P03AtanSeries.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanSeries_exact : atser q11EdgeS001G036082P03AtanRatio = q11EdgeS001G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P03AtanRatio q11EdgeS001G036082P03AtanDown q11EdgeS001G036082P03AtanUp q11EdgeS001G036082P03AtanH0 q11EdgeS001G036082P03AtanP6 q11EdgeS001G036082P03AtanSeries
    q11EdgeS001G036082P03AtanDown_exact q11EdgeS001G036082P03AtanUp_exact q11EdgeS001G036082P03AtanH0_exact q11EdgeS001G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03AtanDown = N3.frac (2598523539) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G036082P03AtanUp = N3.frac (83152753249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P03AtanH0 = N3.frac (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_777911c103ae7968
  have hBridge7 : q11EdgeS001G036082P03AtanP6 = N3.frac (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e7d361a703bcd9f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2598523539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2598523539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2598523539 : Int) * (881319304113529700911048933360907463670261921302852789842559974252018692681587130920426567937066939312478533 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (2290128957114106456192990398519160426747962936800828522257712197113104491201111191576203172705451112422159944432688287 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) = N3.frac (2290128957114106456192990398519160426747962936800828522257712197113104491201111191576203172705451112422159944432688287) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2598523539 : Int) * (94780689416572727269568740550070270232565078875427181907057866171287916867191597508755392226190345477506750723121 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) = N3.frac (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat)) = N3.frac (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2290128957114106456192990398519160426747962936800828522257712197113104491201111191576203172705451112422159944432688287 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) - ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat))) = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2290128957114106456192990398519160426747962936800828522257712197113104491201111191576203172705451112422159944432688287 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (246289852491612408515401570697941405303411361807189180865924775481203457925672502949514645292933225017843486785435190045219 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (35148191742705927080914249477844222532931539401278872857374625520388659322864979499139409876844613547498681123256301469098184723264748740259 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) + ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat))) = N3.frac (35148191742705927080914249477844222532931539401278872857374625520388659322864979499139409876844613547498681123256301469098184723264748740259) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83152753249 : Int) * 34359738368 - (2598523539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G036082P03AtanUp - q11EdgeS001G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((35148191742705927080914249477844222532931539401278872857374625520388659322864979499139409876844613547498681123256301469098184723264748740259 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) + ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P03AtanUp - q11EdgeS001G036082P03AtanDown)) = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P03AtanSeries.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d961c82c219728a
  have hBridge52 : q11EdgeS001G036082P03AtanSeries.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_403f3463b1228475
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) - ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat))) = q11EdgeS001G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanH0) + ((q11EdgeS001G036082P03AtanDown * q11EdgeS001G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P03AtanUp - q11EdgeS001G036082P03AtanDown)) = q11EdgeS001G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b50b87247492cf8f : q11EdgeS001G036082P03AtanShifted.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5379830eb56a5fbf : q11EdgeS001G036082P03AtanShifted.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanShifted_exact : atanS q11EdgeS001G036082P03AtanReduced = q11EdgeS001G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P03AtanReduced q11EdgeS001G036082P03AtanRatio q11EdgeS001G036082P03AtanIndex q11EdgeS001G036082P03AtanSeries q11EdgeS001G036082P03AtanShifted
    q11EdgeS001G036082P03AtanIndex_exact q11EdgeS001G036082P03AtanRatio_exact q11EdgeS001G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03AtanSeries.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d961c82c219728a
  have hBridge5 : q11EdgeS001G036082P03AtanSeries.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_403f3463b1228475
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P03AtanSeries.lo) = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P03AtanSeries.hi) = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P03AtanShifted.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b50b87247492cf8f
  have hBridge17 : q11EdgeS001G036082P03AtanShifted.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5379830eb56a5fbf
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P03AtanSeries.lo) = q11EdgeS001G036082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P03AtanSeries.hi) = q11EdgeS001G036082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0cfd575edf40ffe2 : q11EdgeS001G036082P03AtanPositive.lo = N3.frac (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5056c2b9f6b4089b : q11EdgeS001G036082P03AtanPositive.hi = N3.frac (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P03AtanPositive_exact : atanP q11EdgeS001G036082P03AtanMagnitude = q11EdgeS001G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P03AtanMagnitude q11EdgeS001G036082P03AtanReduced q11EdgeS001G036082P03AtanShifted q11EdgeS001G036082P03AtanPositive
    q11EdgeS001G036082P03AtanReduced_exact q11EdgeS001G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03AtanMagnitude = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (656834080468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656834080468749999 rfl
  have hInt7 : (1 : Int) * 656834080468750000 < (8685180956553847839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8028346876085097838 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P03AtanShifted.lo = N3.frac (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b50b87247492cf8f
  have hBridge24 : q11EdgeS001G036082P03AtanShifted.hi = N3.frac (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5379830eb56a5fbf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (35148191743129425976760034340276777555869653840234542033468862640711176727069574825237040377434062763274780323341062303169895687528787304099 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P03AtanShifted.hi) = N3.frac (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (35148191742705737437727830936289665673722101986396789230626033984719392560787858972476807109017342421221805564673037729613359938168413921629 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P03AtanShifted.lo) = N3.frac (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P03AtanPositive.lo = N3.frac (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0cfd575edf40ffe2
  have hBridge46 : q11EdgeS001G036082P03AtanPositive.hi = N3.frac (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5056c2b9f6b4089b
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P03AtanShifted.hi) = q11EdgeS001G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P03AtanShifted.lo) = q11EdgeS001G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P03AtanValue_exact : atanI q11EdgeS001G036082P03AtanArgument = q11EdgeS001G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P03AtanArgument q11EdgeS001G036082P03AtanMagnitude q11EdgeS001G036082P03AtanPositive q11EdgeS001G036082P03AtanValue
    q11EdgeS001G036082P03AtanMagnitude_exact q11EdgeS001G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03AtanArgument = N3.frac (8685180956553847839) (656834080468750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (656834080468750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656834080468749999 rfl
  have hInt7 : (0 : Int) * 656834080468750000 ≤ (8685180956553847839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8685180956553847839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P03AtanPositive.lo = N3.frac (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0cfd575edf40ffe2
  have hBridge10 : q11EdgeS001G036082P03AtanPositive.hi = N3.frac (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5056c2b9f6b4089b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644114060223 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2915319311198674605667596277746641764688051873820085416167439836194515558166841156559492782174499059300483930998681398427002951990657454626028367867019264 rfl
  have hInt13 : (13280496390325732251962665673053327234255442825164201449722854559829767166069080264640624085710030976348659047504762301165869698262366116104775086436917289 : Int) * 1099511627776 < ((1644114060223 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5966096253009119552533980036900483954159543366023730237418640356430239414996138839162153235458280837261079595952886522855567070351179345373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P03AtanPositive.lo) = N3.frac (1644114060223) 1099511627776 := root129_rdn_cert (1644114060223 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644114060225 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2919296465901613198035882535747336871869708044699875603405495528836592047122728206582362404506683016868000220301142170141240988810191049234896705235714047 rfl
  have hInt17 : (13280496390333813469563686737919408469644296773285550954714088627032247508494910824538536245364677975136566265146866488688009633919286839135374643091595223 : Int) * 1099511627776 ≤ (1644114060225 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5962119098306180960165693778899788846977887195143940050180584663788162926040251789139283613126096879693563306650425751141329033531645750765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS001G036082P03AtanPositive.hi) = N3.frac (1644114060225) 1099511627776 := root129_rup_cert (1644114060225 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P03AtanValue.lo = N3.frac (1644114060223) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P03AtanValue.hi = N3.frac (1644114060225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644114060223 : Int) * 1099511627776 = (1644114060223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P03AtanPositive.lo) = q11EdgeS001G036082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644114060225 : Int) * 1099511627776 = (1644114060225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P03AtanPositive.hi) = q11EdgeS001G036082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P03 : EV := ⟨⟨((-303664755255 : Rat) / 549755813888), ((-75916188813 : Rat) / 137438953472)⟩, ⟨((1265106254057 : Rat) / 2199023255552), ((1265106254063 : Rat) / 2199023255552)⟩, ⟨((1644114060223 : Rat) / 1099511627776), ((1644114060225 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P03AtU_exact : edge q11EdgeS001G036082P03U q11EdgeS001G036082Y = q11EdgeS001G036082P03 := by
  refine q11Edge082_exact q11EdgeS001G036082P03U q11EdgeS001G036082Y q11EdgeS001G036082P03LogArgument q11EdgeS001G036082P03AtanArgument q11EdgeS001G036082P03LogValue q11EdgeS001G036082P03AtanValue q11EdgeS001G036082P03
    q11EdgeS001G036082P03LogArgument_exact q11EdgeS001G036082P03AtanArgument_exact q11EdgeS001G036082P03LogValue_exact q11EdgeS001G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P03U = N3.frac (8685180956553847839) (4899661353129711250) := rfl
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
  have hInt17 : 0 < (4899661353129711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4899661353129711249 rfl
  have hInt18 : (0 : Int) * 4899661353129711250 ≤ (8685180956553847839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8685180956553847839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P03LogValue.lo = N3.frac (1265106254057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082P03LogValue.hi = N3.frac (1265106254063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265106254057 : Int) * (2199023255552 : Int) = (1265106254057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) = N3.frac (1265106254057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265106254063 : Int) * (2199023255552 : Int) = (1265106254063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) = N3.frac (1265106254063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P03AtanValue.lo = N3.frac (1644114060223) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P03AtanValue.hi = N3.frac (1644114060225) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265106254057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933917001495 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933917001495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2154893851972323027422543872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8685180956553847839 : Int) * (-933917001495 : Int) * (2154893851972323027422543872000 : Int) = (-1622247631277249088460673103861 : Int) * 4899661353129711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1622247631277249088460673103861) (2154893851972323027422543872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1644114060223 : Int) * (538723462993080756855635968 : Int) = (107991014693231726556953125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.lo) = N3.frac (107991014693231726556953125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2154893851972323027422543872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2154893851972323027422543872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1622247631277249088460673103861 : Int) * 538723462993080756855635968 + (107991014693231726556953125 : Int) * 2154893851972323027422543872000) * (2154893851972323027422543872000 : Int) = (-1190283572504322182232860603861 : Int) * 2154893851972323027422543872000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.lo)) = N3.frac (-1190283572504322182232860603861) (2154893851972323027422543872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265106254063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933917001489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-933917001489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4899661353129711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8685180956553847839 : Int) * (-933917001489 : Int) * (10774469259861615137112719360000 : Int) = (-8111238156334134356564042432271 : Int) * 4899661353129711250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8111238156334134356564042432271) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1644114060225 : Int) * (538723462993080756855635968 : Int) = (107991014693363093373046875 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.hi) = N3.frac (107991014693363093373046875) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8111238156334134356564042432271 : Int) * 538723462993080756855635968 + (107991014693363093373046875 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-5951417862466872489103104932271 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.hi)) = N3.frac (-5951417862466872489103104932271) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2154893851972323027422543872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-607329510510 : Int) * 2154893851972323027422543872000 ≤ (-1190283572504322182232860603861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99542929737807892649674276864 rfl
  have hInt80 : (-1190283572504322182232860603861 : Int) * 1099511627776 < ((-607329510510 : Int)+1) * 2154893851972323027422543872000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2055350922234515134772869595135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.lo))) = N3.frac (-607329510510) 1099511627776 := root129_rdn_cert (-607329510510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-607329510504 : Int)-1) * 10774469259861615137112719360000 < (-5951417862466872489103104932271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6810899891778581541215434440703 rfl
  have hInt84 : (-5951417862466872489103104932271 : Int) * 1099511627776 ≤ (-607329510504 : Int) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3963569368083033595897284919296 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.hi))) = N3.frac (-607329510504) 1099511627776 := root129_rup_cert (-607329510504 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P03.g.lo = N3.frac (-303664755255) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-607329510510 : Int) * 549755813888 = (-303664755255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.lo))) = q11EdgeS001G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P03.g.hi = N3.frac (-75916188813) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-607329510504 : Int) * 137438953472 = (-75916188813 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P03AtanValue.hi))) = q11EdgeS001G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P03.l.lo = N3.frac (1265106254057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265106254057 : Int) * 2199023255552 = (1265106254057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.lo) = q11EdgeS001G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P03.l.hi = N3.frac (1265106254063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265106254063 : Int) * 2199023255552 = (1265106254063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P03LogValue.hi) = q11EdgeS001G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P03.a.lo = N3.frac (1644114060223) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644114060223 : Int) * 1099511627776 = (1644114060223 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P03AtanValue.lo = q11EdgeS001G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P03.a.hi = N3.frac (1644114060225) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644114060225 : Int) * 1099511627776 = (1644114060225 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P03AtanValue.hi = q11EdgeS001G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P03_exact : edge (q11EdgeS001G036082X - pinnedEdge 3) q11EdgeS001G036082Y = q11EdgeS001G036082P03 := by
  rw [q11EdgeS001G036082P03U_exact]
  exact q11EdgeS001G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
