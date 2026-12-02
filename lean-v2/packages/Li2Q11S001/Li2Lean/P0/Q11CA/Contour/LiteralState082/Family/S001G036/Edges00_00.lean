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
def q11EdgeS001G036082P00U : Rat := ((42090215855909958231 : Rat) / 19598645412518845000)
def q11EdgeS001G036082P00LogArgument : Rat := ((1778489166945337711352991553992164649361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082P00AtanArgument : Rat := ((42090215855909958231 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082P00U_exact : q11EdgeS001G036082X - pinnedEdge 0 = q11EdgeS001G036082P00U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (8 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (42090215855909958231 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 0) = N3.frac (42090215855909958231) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P00U = N3.frac (42090215855909958231) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42090215855909958231 : Int) * 19598645412518845000 = (42090215855909958231 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 0) = q11EdgeS001G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P00LogArgument_exact : q11EdgeS001G036082P00U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P00LogArgument := by
  have hBridge1 : q11EdgeS001G036082P00U = N3.frac (42090215855909958231) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42090215855909958231 : Int) * (42090215855909958231 : Int) * (384106902005645968101847480134025000000 : Int) = (1771586270797094057749475928992164649361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082P00U * q11EdgeS001G036082P00U) = N3.frac (1771586270797094057749475928992164649361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00U ^ 2) = (q11EdgeS001G036082P00U * q11EdgeS001G036082P00U) := pow_two q11EdgeS001G036082P00U
  have hBridge8 : (q11EdgeS001G036082P00U ^ 2) = N3.frac (1771586270797094057749475928992164649361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1771586270797094057749475928992164649361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P00U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P00LogArgument = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 = (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P00U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P00AtanArgument_exact : q11EdgeS001G036082P00U / q11EdgeS001G036082Y = q11EdgeS001G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P00U = N3.frac (42090215855909958231) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42090215855909958231 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (42090215855909958231 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P00U / q11EdgeS001G036082Y) = N3.frac (42090215855909958231) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P00AtanArgument = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42090215855909958231 : Int) * 2627336321875000000 = (42090215855909958231 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082P00U / q11EdgeS001G036082Y) = q11EdgeS001G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P00LogK : Int := 2
def q11EdgeS001G036082P00LogDown : Rat := ((1272737816425 : Rat) / 1099511627776)
def q11EdgeS001G036082P00LogUp : Rat := ((636368908213 : Rat) / 549755813888)
def q11EdgeS001G036082P00LogY : Rat := ((173226188649 : Rat) / 2372249444201)
theorem q11EdgeS001G036082P00LogK_exact : logRed q11EdgeS001G036082P00LogArgument = q11EdgeS001G036082P00LogK := by
  have hBridge1 : q11EdgeS001G036082P00LogArgument = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-69142340256468458418369925159218535759 : Int) * 1778489166945337711352991553992164649361 + (320142393904627526504060311482727448723 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P00LogArgument.num = (1778489166945337711352991553992164649361 : Int) ∧ q11EdgeS001G036082P00LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-69142340256468458418369925159218535759) (320142393904627526504060311482727448723) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1778489166945337711352991553992164649361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1778489166945337711352991553992164649361 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1778489166945337711352991553992164649361 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1778489166945337711352991553992164649361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P00LogArgument / pow2z (2 : Int)) = N3.frac (1778489166945337711352991553992164649361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1778489166945337711352991553992164649361 : Int) * 3 ≤ (4 : Int) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810242931254322355570585020167906051917 rfl
  have hBridge42 : (q11EdgeS001G036082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1536427608022583872407389920536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536427608022583872407389920536099999999 rfl
  have hInt45 : (2 : Int) * 1536427608022583872407389920536100000000 ≤ (1778489166945337711352991553992164649361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2262612284790845389244194820904293948083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1778489166945337711352991553992164649361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G036082P00LogDown_exact : rdn (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK) = q11EdgeS001G036082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogArgument = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1778489166945337711352991553992164649361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK) = N3.frac (1778489166945337711352991553992164649361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272737816425 : Int) * 1536427608022583872407389920536100000000 ≤ (1778489166945337711352991553992164649361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301270769563923360434565383274888251136 rfl
  have hInt18 : (1778489166945337711352991553992164649361 : Int) * 1099511627776 < ((1272737816425 : Int)+1) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1235156838458660511972824537261211748863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK)) = N3.frac (1272737816425) 1099511627776 := root129_rdn_cert (1272737816425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P00LogDown = N3.frac (1272737816425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272737816425 : Int) * 1099511627776 = (1272737816425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK)) = q11EdgeS001G036082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P00LogUp_exact : rup (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK) = q11EdgeS001G036082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogArgument = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1778489166945337711352991553992164649361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1778489166945337711352991553992164649361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK) = N3.frac (1778489166945337711352991553992164649361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272737816426 : Int)-1) * 1536427608022583872407389920536100000000 < (1778489166945337711352991553992164649361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301270769563923360434565383274888251135 rfl
  have hInt18 : (1778489166945337711352991553992164649361 : Int) * 1099511627776 ≤ (1272737816426 : Int) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1235156838458660511972824537261211748864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK)) = N3.frac (1272737816426) 1099511627776 := root129_rup_cert (1272737816426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P00LogUp = N3.frac (636368908213) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272737816426 : Int) * 549755813888 = (636368908213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P00LogArgument / pow2z q11EdgeS001G036082P00LogK)) = q11EdgeS001G036082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P00LogY_exact : logCoordinate q11EdgeS001G036082P00LogDown = q11EdgeS001G036082P00LogY := by
  have hBridge1 : q11EdgeS001G036082P00LogDown = N3.frac (1272737816425) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1272737816425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (173226188649 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P00LogDown - (1 : Rat)) = N3.frac (173226188649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1272737816425 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2372249444201 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P00LogDown + (1 : Rat)) = N3.frac (2372249444201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173226188649 : Int) * 1099511627776 * (2372249444201 : Int) = (173226188649 : Int) * 1099511627776 * (2372249444201 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P00LogDown - (1 : Rat)) / (q11EdgeS001G036082P00LogDown + (1 : Rat))) = N3.frac (173226188649) (2372249444201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P00LogDown = ((q11EdgeS001G036082P00LogDown - (1 : Rat)) / (q11EdgeS001G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P00LogDown = N3.frac (173226188649) (2372249444201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt23 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173226188649 : Int) * 2372249444201 = (173226188649 : Int) * 2372249444201 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P00LogDown = q11EdgeS001G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P00LogH0 : Rat := ((310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116 : Rat) / 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055)
def q11EdgeS001G036082P00LogH1 : Rat := ((55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583 : Rat) / 165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165)
def q11EdgeS001G036082P00LogH2 : Rat := ((1967943527433812953928141416155461967607623409505449956785409892016768482976 : Rat) / 9802228244596467601610843629227636797758677269596596544501325085492869586055)
def q11EdgeS001G036082P00LogH3 : Rat := ((49973675790166106601477045099866791488727456317553 : Rat) / 348364666415515588522056219071217576473863947784811)
def q11EdgeS001G036082P00LogH4 : Rat := ((62173307492536217965819220 : Rat) / 557129175125683387840311699)
def q11EdgeS001G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P00LogP1 : Rat := ((30007312433858936445201 : Rat) / 5627567425511953412528401)
def q11EdgeS001G036082P00LogP2 : Rat := ((900438799503225128032211352784960530475930401 : Rat) / 31669515128683235320186929006474325133987631616801)
def q11EdgeS001G036082P00LogP3 : Rat := ((27019748384262141309565348707114701017148891058592062516328026455601 : Rat) / 178222331719935774574742611440502487231975950356301755354569547008961265201)
def q11EdgeS001G036082P00LogP4 : Rat := ((810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801 : Rat) / 1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601)
def q11EdgeS001G036082P00LogP5 : Rat := ((24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001 : Rat) / 5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001)
def q11EdgeS001G036082P00LogP6 : Rat := ((730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201 : Rat) / 31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401)
theorem q11EdgeS001G036082P00LogH6_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 6 0 = q11EdgeS001G036082P00LogH6 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P00LogH5_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 5 1 = q11EdgeS001G036082P00LogH5 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5627567425511953412528401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH6)) = q11EdgeS001G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 5 0 q11EdgeS001G036082P00LogH6 q11EdgeS001G036082P00LogH5 q11EdgeS001G036082P00LogH6_exact hBridge32
theorem q11EdgeS001G036082P00LogH4_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 4 2 = q11EdgeS001G036082P00LogH4 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH4 = N3.frac (62173307492536217965819220) (557129175125683387840311699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61903241680631487537812411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (1 : Int) * (61903241680631487537812411 : Int) = (30007312433858936445201 : Int) * 5627567425511953412528401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH5) = N3.frac (30007312433858936445201) (61903241680631487537812411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61903241680631487537812411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557129175125683387840311699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61903241680631487537812411 + (30007312433858936445201 : Int) * 9) * (557129175125683387840311699 : Int) = (62173307492536217965819220 : Int) * 9 * 61903241680631487537812411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH5)) = N3.frac (62173307492536217965819220) (557129175125683387840311699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557129175125683387840311699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557129175125683387840311699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62173307492536217965819220 : Int) * 557129175125683387840311699 = (62173307492536217965819220 : Int) * 557129175125683387840311699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH5)) = q11EdgeS001G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 4 1 q11EdgeS001G036082P00LogH5 q11EdgeS001G036082P00LogH4 q11EdgeS001G036082P00LogH5_exact hBridge32
theorem q11EdgeS001G036082P00LogH3_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 3 3 = q11EdgeS001G036082P00LogH3 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH3 = N3.frac (49973675790166106601477045099866791488727456317553) (348364666415515588522056219071217576473863947784811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH4 = N3.frac (62173307492536217965819220) (557129175125683387840311699) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557129175125683387840311699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (62173307492536217965819220 : Int) * (348364666415515588522056219071217576473863947784811 : Int) = (207294873663879669754728089692851992461178062580 : Int) * 5627567425511953412528401 * 557129175125683387840311699 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH4) = N3.frac (207294873663879669754728089692851992461178062580) (348364666415515588522056219071217576473863947784811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348364666415515588522056219071217576473863947784811 + (207294873663879669754728089692851992461178062580 : Int) * 7) * (348364666415515588522056219071217576473863947784811 : Int) = (49973675790166106601477045099866791488727456317553 : Int) * 7 * 348364666415515588522056219071217576473863947784811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH4)) = N3.frac (49973675790166106601477045099866791488727456317553) (348364666415515588522056219071217576473863947784811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49973675790166106601477045099866791488727456317553 : Int) * 348364666415515588522056219071217576473863947784811 = (49973675790166106601477045099866791488727456317553 : Int) * 348364666415515588522056219071217576473863947784811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH4)) = q11EdgeS001G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 3 2 q11EdgeS001G036082P00LogH4 q11EdgeS001G036082P00LogH3 q11EdgeS001G036082P00LogH4_exact hBridge32
theorem q11EdgeS001G036082P00LogH2_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 2 4 = q11EdgeS001G036082P00LogH2 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH2 = N3.frac (1967943527433812953928141416155461967607623409505449956785409892016768482976) (9802228244596467601610843629227636797758677269596596544501325085492869586055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH3 = N3.frac (49973675790166106601477045099866791488727456317553) (348364666415515588522056219071217576473863947784811) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348364666415515588522056219071217576473863947784811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1960445648919293520322168725845527359551735453919319308900265017098573917211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (49973675790166106601477045099866791488727456317553 : Int) * (1960445648919293520322168725845527359551735453919319308900265017098573917211 : Int) = (1499575702903886721194538061986921611177591117226129577028974983638913153 : Int) * 5627567425511953412528401 * 348364666415515588522056219071217576473863947784811 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH3) = N3.frac (1499575702903886721194538061986921611177591117226129577028974983638913153) (1960445648919293520322168725845527359551735453919319308900265017098573917211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1960445648919293520322168725845527359551735453919319308900265017098573917211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9802228244596467601610843629227636797758677269596596544501325085492869586055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1960445648919293520322168725845527359551735453919319308900265017098573917211 + (1499575702903886721194538061986921611177591117226129577028974983638913153 : Int) * 5) * (9802228244596467601610843629227636797758677269596596544501325085492869586055 : Int) = (1967943527433812953928141416155461967607623409505449956785409892016768482976 : Int) * 5 * 1960445648919293520322168725845527359551735453919319308900265017098573917211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH3)) = N3.frac (1967943527433812953928141416155461967607623409505449956785409892016768482976) (9802228244596467601610843629227636797758677269596596544501325085492869586055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9802228244596467601610843629227636797758677269596596544501325085492869586055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9802228244596467601610843629227636797758677269596596544501325085492869586055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1967943527433812953928141416155461967607623409505449956785409892016768482976 : Int) * 9802228244596467601610843629227636797758677269596596544501325085492869586055 = (1967943527433812953928141416155461967607623409505449956785409892016768482976 : Int) * 9802228244596467601610843629227636797758677269596596544501325085492869586055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH3)) = q11EdgeS001G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 2 3 q11EdgeS001G036082P00LogH3 q11EdgeS001G036082P00LogH2 q11EdgeS001G036082P00LogH3_exact hBridge32
theorem q11EdgeS001G036082P00LogH1_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 1 5 = q11EdgeS001G036082P00LogH1 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH1 = N3.frac (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583) (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH2 = N3.frac (1967943527433812953928141416155461967607623409505449956785409892016768482976) (9802228244596467601610843629227636797758677269596596544501325085492869586055) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9802228244596467601610843629227636797758677269596596544501325085492869586055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (1967943527433812953928141416155461967607623409505449956785409892016768482976 : Int) * (55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055 : Int) = (59052696279896870454814690026040203938640275696071583931254665665033223385518858030058818925398176 : Int) * 5627567425511953412528401 * 9802228244596467601610843629227636797758677269596596544501325085492869586055 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH2) = N3.frac (59052696279896870454814690026040203938640275696071583931254665665033223385518858030058818925398176) (55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055 + (59052696279896870454814690026040203938640275696071583931254665665033223385518858030058818925398176 : Int) * 3) * (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 : Int) = (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583 : Int) * 3 * 55162700366724297545096500493075372922138368181306570897052524212931987379006663221126402651801048055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH2)) = N3.frac (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583) (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583 : Int) * 165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 = (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583 : Int) * 165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH2)) = q11EdgeS001G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 1 4 q11EdgeS001G036082P00LogH2 q11EdgeS001G036082P00LogH1 q11EdgeS001G036082P00LogH2_exact hBridge32
theorem q11EdgeS001G036082P00LogH0_exact : hsum (q11EdgeS001G036082P00LogY ^ 2) 0 6 = q11EdgeS001G036082P00LogH0 := by
  have hBridge1 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt2 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge6 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge8 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P00LogH0 = N3.frac (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116) (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P00LogH1 = N3.frac (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583) (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165) := rfl
  have hInt19 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30007312433858936445201 : Int) * (55339858455563988156460944563153493533954289008394785648846288209927087049163219795216579108577242583 : Int) * (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) = (553533474240546287044727961691846869777559144599286376255564400246696931431909019132241102981692237315044690863989554398061 : Int) * 5627567425511953412528401 * 165488101100172892635289501479226118766415104543919712691157572638795962137019989663379207955403144165 := rfl
  have hBridge23 : ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH1) = N3.frac (553533474240546287044727961691846869777559144599286376255564400246696931431909019132241102981692237315044690863989554398061) (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 + (553533474240546287044727961691846869777559144599286376255564400246696931431909019132241102981692237315044690863989554398061 : Int) * 1) * (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) = (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116 : Int) * 1 * 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH1)) = N3.frac (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116) (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116 : Int) * 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 = (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116 : Int) * 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P00LogY ^ 2) * q11EdgeS001G036082P00LogH1)) = q11EdgeS001G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 0 5 q11EdgeS001G036082P00LogH1 q11EdgeS001G036082P00LogH0 q11EdgeS001G036082P00LogH1_exact hBridge32
theorem q11EdgeS001G036082P00LogP0_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P00LogP0 := by
  have hBridge1 : q11EdgeS001G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P00LogP1_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P00LogP1 := by
  have hBridge1 : q11EdgeS001G036082P00LogP1 = N3.frac (30007312433858936445201) (5627567425511953412528401) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30007312433858936445201 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 1 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP0 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30007312433858936445201 : Int) * 5627567425511953412528401 = (30007312433858936445201 : Int) * 5627567425511953412528401 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP0 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 0 q11EdgeS001G036082P00LogP0 q11EdgeS001G036082P00LogP1 q11EdgeS001G036082P00LogP0_exact hBridge19
theorem q11EdgeS001G036082P00LogP2_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P00LogP2 := by
  have hBridge1 : q11EdgeS001G036082P00LogP2 = N3.frac (900438799503225128032211352784960530475930401) (31669515128683235320186929006474325133987631616801) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP1 = N3.frac (30007312433858936445201) (5627567425511953412528401) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31669515128683235320186929006474325133987631616801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30007312433858936445201 : Int) * (30007312433858936445201 : Int) * (31669515128683235320186929006474325133987631616801 : Int) = (900438799503225128032211352784960530475930401 : Int) * 5627567425511953412528401 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP1 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (900438799503225128032211352784960530475930401) (31669515128683235320186929006474325133987631616801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31669515128683235320186929006474325133987631616801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31669515128683235320186929006474325133987631616801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (900438799503225128032211352784960530475930401 : Int) * 31669515128683235320186929006474325133987631616801 = (900438799503225128032211352784960530475930401 : Int) * 31669515128683235320186929006474325133987631616801 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP1 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 1 q11EdgeS001G036082P00LogP1 q11EdgeS001G036082P00LogP2 q11EdgeS001G036082P00LogP1_exact hBridge19
theorem q11EdgeS001G036082P00LogP3_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P00LogP3 := by
  have hBridge1 : q11EdgeS001G036082P00LogP3 = N3.frac (27019748384262141309565348707114701017148891058592062516328026455601) (178222331719935774574742611440502487231975950356301755354569547008961265201) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP2 = N3.frac (900438799503225128032211352784960530475930401) (31669515128683235320186929006474325133987631616801) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (31669515128683235320186929006474325133987631616801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178222331719935774574742611440502487231975950356301755354569547008961265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (900438799503225128032211352784960530475930401 : Int) * (30007312433858936445201 : Int) * (178222331719935774574742611440502487231975950356301755354569547008961265201 : Int) = (27019748384262141309565348707114701017148891058592062516328026455601 : Int) * 31669515128683235320186929006474325133987631616801 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP2 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (27019748384262141309565348707114701017148891058592062516328026455601) (178222331719935774574742611440502487231975950356301755354569547008961265201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178222331719935774574742611440502487231975950356301755354569547008961265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178222331719935774574742611440502487231975950356301755354569547008961265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27019748384262141309565348707114701017148891058592062516328026455601 : Int) * 178222331719935774574742611440502487231975950356301755354569547008961265201 = (27019748384262141309565348707114701017148891058592062516328026455601 : Int) * 178222331719935774574742611440502487231975950356301755354569547008961265201 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP2 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 2 q11EdgeS001G036082P00LogP2 q11EdgeS001G036082P00LogP3 q11EdgeS001G036082P00LogP2_exact hBridge19
theorem q11EdgeS001G036082P00LogP4_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P00LogP4 := by
  have hBridge1 : q11EdgeS001G036082P00LogP4 = N3.frac (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801) (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP3 = N3.frac (27019748384262141309565348707114701017148891058592062516328026455601) (178222331719935774574742611440502487231975950356301755354569547008961265201) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (178222331719935774574742611440502487231975950356301755354569547008961265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27019748384262141309565348707114701017148891058592062516328026455601 : Int) * (30007312433858936445201 : Int) * (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 : Int) = (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801 : Int) * 178222331719935774574742611440502487231975950356301755354569547008961265201 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP3 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801) (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801 : Int) * 1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 = (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801 : Int) * 1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP3 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 3 q11EdgeS001G036082P00LogP3 q11EdgeS001G036082P00LogP4 q11EdgeS001G036082P00LogP3_exact hBridge19
theorem q11EdgeS001G036082P00LogP5_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P00LogP5 := by
  have hBridge1 : q11EdgeS001G036082P00LogP5 = N3.frac (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001) (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP4 = N3.frac (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801) (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (810790031650809261077126777114745838905866747463689936447329533753278363850654806596020801 : Int) * (30007312433858936445201 : Int) * (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 : Int) = (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001 : Int) * 1002958188485896319001754554419552234947970330569210379946409531144217952345575694929570957305473601 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP4 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001) (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001 : Int) * 5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 = (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001 : Int) * 5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP4 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 4 q11EdgeS001G036082P00LogP4 q11EdgeS001G036082P00LogP5 q11EdgeS001G036082P00LogP4_exact hBridge19
theorem q11EdgeS001G036082P00LogP6_exact : (q11EdgeS001G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P00LogP6 := by
  have hBridge1 : q11EdgeS001G036082P00LogP6 = N3.frac (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201) (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401) := rfl
  have hBridge2 : q11EdgeS001G036082P00LogP5 = N3.frac (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001) (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001) := rfl
  have hBridge3 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hInt4 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge8 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge10 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge9.trans hBridge8
  have hInt11 : (5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24329629798004209362021761695277009485660779997956866033343185184677389838777113394385692291807649107082792626001 : Int) * (30007312433858936445201 : Int) * (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 : Int) = (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201 : Int) * 5644214830673708063960340292442186719457619956681454915866705149979205996312829511098497978919168505250171184719046168242001 * 5627567425511953412528401 := rfl
  have hBridge15 : (q11EdgeS001G036082P00LogP5 * (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201) (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201 : Int) * 31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 = (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201 : Int) * 31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 := rfl
  have hBridge19 : (q11EdgeS001G036082P00LogP5 * (q11EdgeS001G036082P00LogY ^ 2)) = q11EdgeS001G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00LogY ^ 2) 5 q11EdgeS001G036082P00LogP5 q11EdgeS001G036082P00LogP6 q11EdgeS001G036082P00LogP5_exact hBridge19
def q11EdgeS001G036082P00LogPositive : QI := ⟨((1685109976759 : Rat) / 1099511627776), ((210638747095 : Rat) / 137438953472)⟩
theorem q11EdgeS001G036082P00LogPositive_exact : logPos q11EdgeS001G036082P00LogArgument q11EdgeS001G036082P00LogK = q11EdgeS001G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P00LogArgument q11EdgeS001G036082P00LogK q11EdgeS001G036082P00LogDown q11EdgeS001G036082P00LogUp q11EdgeS001G036082P00LogY q11EdgeS001G036082P00LogH0 q11EdgeS001G036082P00LogP6 q11EdgeS001G036082P00LogPositive
    q11EdgeS001G036082P00LogDown_exact q11EdgeS001G036082P00LogUp_exact q11EdgeS001G036082P00LogY_exact q11EdgeS001G036082P00LogH0_exact q11EdgeS001G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00LogDown = N3.frac (1272737816425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P00LogUp = N3.frac (636368908213) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P00LogY = N3.frac (173226188649) (2372249444201) := rfl
  have hBridge7 : q11EdgeS001G036082P00LogH0 = N3.frac (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116) (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055) := rfl
  have hBridge8 : q11EdgeS001G036082P00LogP6 = N3.frac (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201) (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1272737816425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272737816424 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2372249444201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372249444200 rfl
  have hInt15 : (0 : Int) * 2372249444201 ≤ (173226188649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173226188649 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G036082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173226188649 : Int) * (310985349161294489804863444046012116439946656762079306748924347649103026728637532129549629943535960026074459850411528807708116 : Int) * (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) = (53870806760889533219981482155998350718565953843764801500388307923692780563731854471415162904007099429592097340968163809528544147544375284 : Int) * 2372249444201 * 310431815687053943517818716084320269570169097617480020372668783248856329797205623110417388840554267788759415159547539253310055 := rfl
  have hBridge21 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0) = N3.frac (53870806760889533219981482155998350718565953843764801500388307923692780563731854471415162904007099429592097340968163809528544147544375284) (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (53870806760889533219981482155998350718565953843764801500388307923692780563731854471415162904007099429592097340968163809528544147544375284 : Int) * (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) = (107741613521779066439962964311996701437131907687529603000776615847385561127463708942830325808014198859184194681936327619057088295088750568 : Int) * 1 * 736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) = N3.frac (107741613521779066439962964311996701437131907687529603000776615847385561127463708942830325808014198859184194681936327619057088295088750568) (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75350232416121028364690988203479540505658816150300499858220373879493280697677773118542920676489290382080322541531621335297565181271070551690615128676920474694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173226188649 : Int) * (730066802748836595907084667009098500203072440771764208474044347901601618223329786197319108989201662383727520425058982059806154824271201 : Int) * (75350232416121028364690988203479540505658816150300499858220373879493280697677773118542920676489290382080322541531621335297565181271070551690615128676920474694601 : Int) = (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 2372249444201 * 31763199523690825348309843384441852138288878810884626017108074428135289189943458573053958107832712723108534653823194602413447995811172168002653570401 := rfl
  have hBridge31 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) = N3.frac (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449) (75350232416121028364690988203479540505658816150300499858220373879493280697677773118542920676489290382080322541531621335297565181271070551690615128676920474694601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2372249444201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (173226188649 : Int) * (173226188649 : Int) * (5627567425511953412528401 : Int) = (30007312433858936445201 : Int) * 2372249444201 * 2372249444201 := rfl
  have hBridge36 : (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) = N3.frac (30007312433858936445201) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G036082P00LogY ^ 2) = (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogY) := pow_two q11EdgeS001G036082P00LogY
  have hBridge38 : (q11EdgeS001G036082P00LogY ^ 2) = N3.frac (30007312433858936445201) (5627567425511953412528401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5627567425511953412528401 - (30007312433858936445201 : Int) * 1) * (5627567425511953412528401 : Int) = (5597560113078094476083200 : Int) * 1 * 5627567425511953412528401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2)) = N3.frac (5597560113078094476083200) (5627567425511953412528401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75350232416121028364690988203479540505658816150300499858220373879493280697677773118542920676489290382080322541531621335297565181271070551690615128676920474694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5627567425511953412528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74948449941543438507399672488234400657203360076325720950707035259147430805643627627162094626509022769937203063247076915944485911477007005123122564197497647923200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5597560113078094476083200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 5627567425511953412528401 * (74948449941543438507399672488234400657203360076325720950707035259147430805643627627162094626509022769937203063247076915944485911477007005123122564197497647923200 : Int) = (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 75350232416121028364690988203479540505658816150300499858220373879493280697677773118542920676489290382080322541531621335297565181271070551690615128676920474694601 * (5597560113078094476083200 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))) = N3.frac (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449) (74948449941543438507399672488234400657203360076325720950707035259147430805643627627162094626509022769937203063247076915944485911477007005123122564197497647923200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74948449941543438507399672488234400657203360076325720950707035259147430805643627627162094626509022769937203063247076915944485911477007005123122564197497647923200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * (37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 : Int) = (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 1 * 74948449941543438507399672488234400657203360076325720950707035259147430805643627627162094626509022769937203063247076915944485911477007005123122564197497647923200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2)))) = N3.frac (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449) (37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G036082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G036082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G036082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G036082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((636368908213 : Int) * 1099511627776 - (1272737816425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272737816425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1272737816425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1272737816425 : Int) = (1 : Int) * 1099511627776 * (1272737816425 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) / q11EdgeS001G036082P00LogDown) = N3.frac (1) (1272737816425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((107741613521779066439962964311996701437131907687529603000776615847385561127463708942830325808014198859184194681936327619057088295088750568 : Int) * 37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 - (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055) * (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) = (60309015836817207262718862361009326851793802245575964605412186401523298886976439638493331951225336076675488067505215922343323920935140052920577762375812639753821 : Int) * 736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 * 37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) = N3.frac (60309015836817207262718862361009326851793802245575964605412186401523298886976439638493331951225336076675488067505215922343323920935140052920577762375812639753821) (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G036082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60309015836817207262718862361009326851793802245575964605412186401523298886976439638493331951225336076675488067505215922343323920935140052920577762375812639753821 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) * (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Int) = (12049911312948733557166368756749675933880398304968594072618287428939052034760397722312158726765513166644851032479394156058834220438728206772655198113145803964863095030486020393 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogK : Rat) * L2.lo)) = N3.frac (12049911312948733557166368756749675933880398304968594072618287428939052034760397722312158726765513166644851032479394156058834220438728206772655198113145803964863095030486020393) (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((107741613521779066439962964311996701437131907687529603000776615847385561127463708942830325808014198859184194681936327619057088295088750568 : Int) * 37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 + (126466689699342239927875629802933443395600391434542505929670970629595029207598201756757636311816038871987990480964267893243887575960504508363797449 : Int) * 736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055) * (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) = (60309015836819989529892247890287740115649466781330667814023746336653751648330290729135899111663984744674348020360399658133905134828791418447248893474996643297699 : Int) * 736421702225920990461250695970904178538712134992652691631285677953162367430321794466599531530130561570663039887542463732302008523274741055 * 37474224970771719253699836244117200328601680038162860475353517629573715402821813813581047313254511384968601531623538457972242955738503502561561282098748823961600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) = N3.frac (60309015836819989529892247890287740115649466781330667814023746336653751648330290729135899111663984744674348020360399658133905134828791418447248893474996643297699) (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272737816425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((60309015836819989529892247890287740115649466781330667814023746336653751648330290729135899111663984744674348020360399658133905134828791418447248893474996643297699 : Int) * 1272737816425 + (1 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) * (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) = (60309015837143871219709845950576866484361379476562515615854328660964048723759873637335954680661368808904833176257345542227646026941841348728472908082775821515171 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 * 1272737816425 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) / q11EdgeS001G036082P00LogDown)) = N3.frac (60309015837143871219709845950576866484361379476562515615854328660964048723759873637335954680661368808904833176257345542227646026941841348728472908082775821515171) (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G036082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60309015837143871219709845950576866484361379476562515615854328660964048723759873637335954680661368808904833176257345542227646026941841348728472908082775821515171 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600) * (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Int) = (12049911312954964177699652305847204724471618657682314955371113723271181184526198415570315397684895502996782187677371772757168558430488825781354319411615543093313571642694815447 : Int) * 412216474678488911790698198685289203614618480419791465228888693925310869431039951949391520445799625234654616847858923037694672513123538528177174103086237063577600 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) / q11EdgeS001G036082P00LogDown)) + ((q11EdgeS001G036082P00LogK : Rat) * L2.hi)) = N3.frac (12049911312954964177699652305847204724471618657682314955371113723271181184526198415570315397684895502996782187677371772757168558430488825781354319411615543093313571642694815447) (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685109976759 : Int) * 7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 ≤ (12049911312948733557166368756749675933880398304968594072618287428939052034760397722312158726765513166644851032479394156058834220438728206772655198113145803964863095030486020393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 966611916919321315349057170816872293285329155630660723750926422977731318006709899311209509707628375011331237364961853701826213705677278705250526945381957959060626719761235968 rfl
  have hInt114 : (12049911312948733557166368756749675933880398304968594072618287428939052034760397722312158726765513166644851032479394156058834220438728206772655198113145803964863095030486020393 : Int) * 1099511627776 < ((1685109976759 : Int)+1) * 7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6895793377088722198725234033355056181419765762044194798955843404394073289976687621696166597428137181985102342039085598036429716491533768051058488387531194040939373280238764031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogK : Rat) * L2.lo))) = N3.frac (1685109976759) 1099511627776 := root129_rdn_cert (1685109976759 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685109976760 : Int)-1) * 7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 < (12049911312954964177699652305847204724471618657682314955371113723271181184526198415570315397684895502996782187677371772757168558430488825781354319411615543093313571642694815447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7817251641524485569735353492794195719849435880914343469444330657832140738271820131114444620521390427827784116563548566897903296093815641806584133946045050451770791326879055871 rfl
  have hInt118 : (12049911312954964177699652305847204724471618657682314955371113723271181184526198415570315397684895502996782187677371772757168558430488825781354319411615543093313571642694815447 : Int) * 1099511627776 ≤ (1685109976760 : Int) * 7862405294008043514074291204171928474705094917674855522706769827371804607983397521007376107135765556996433579404047451738255930197211046756309015332913152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45153652483557944338937711377732754855659036760512053262439169539663869711577389892931486614375129168649462840498884840352634103395404949724881386868101548229208673120944128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) / q11EdgeS001G036082P00LogDown)) + ((q11EdgeS001G036082P00LogK : Rat) * L2.hi))) = N3.frac (1685109976760) 1099511627776 := root129_rup_cert (1685109976760 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G036082P00LogPositive.lo = N3.frac (1685109976759) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G036082P00LogPositive.hi = N3.frac (210638747095) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685109976759 : Int) * 1099511627776 = (1685109976759 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogK : Rat) * L2.lo))) = q11EdgeS001G036082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685109976760 : Int) * 137438953472 = (210638747095 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P00LogY * q11EdgeS001G036082P00LogP6) / ((1 : Rat) - (q11EdgeS001G036082P00LogY ^ 2))))) + ((q11EdgeS001G036082P00LogUp - q11EdgeS001G036082P00LogDown) / q11EdgeS001G036082P00LogDown)) + ((q11EdgeS001G036082P00LogK : Rat) * L2.hi))) = q11EdgeS001G036082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G036082P00LogValue : QI := ⟨((1685109976759 : Rat) / 1099511627776), ((210638747095 : Rat) / 137438953472)⟩
theorem q11EdgeS001G036082P00LogValue_exact : logI q11EdgeS001G036082P00LogArgument = q11EdgeS001G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P00LogArgument q11EdgeS001G036082P00LogK q11EdgeS001G036082P00LogPositive q11EdgeS001G036082P00LogValue q11EdgeS001G036082P00LogK_exact q11EdgeS001G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00LogArgument = N3.frac (1778489166945337711352991553992164649361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (1778489166945337711352991553992164649361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1778489166945337711352991553992164649360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P00LogPositive.lo = N3.frac (1685109976759) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082P00LogPositive.hi = N3.frac (210638747095) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G036082P00LogValue.lo = N3.frac (1685109976759) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082P00LogValue.hi = N3.frac (210638747095) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1685109976759 : Int) * 1099511627776 = (1685109976759 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082P00LogPositive.lo = q11EdgeS001G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210638747095 : Int) * 137438953472 = (210638747095 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G036082P00LogPositive.hi = q11EdgeS001G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P00AtanMagnitude : Rat := ((42090215855909958231 : Rat) / 2627336321875000000)
def q11EdgeS001G036082P00AtanReduced : Rat := ((2627336321875000000 : Rat) / 42090215855909958231)
def q11EdgeS001G036082P00AtanRatio : Rat := ((2627336321875000000 : Rat) / 42090215855909958231)
def q11EdgeS001G036082P00AtanDown : Rat := ((68633215041 : Rat) / 1099511627776)
def q11EdgeS001G036082P00AtanUp : Rat := ((34316607521 : Rat) / 549755813888)
def q11EdgeS001G036082P00AtanIndex : Nat := 0
theorem q11EdgeS001G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P00AtanArgument = q11EdgeS001G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P00AtanArgument = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (42090215855909958231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42090215855909958231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P00AtanMagnitude = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42090215855909958231 : Int) * 2627336321875000000 = (42090215855909958231 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082P00AtanArgument = q11EdgeS001G036082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P00AtanMagnitude = q11EdgeS001G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P00AtanMagnitude = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (42090215855909958231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39462879534034958230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (42090215855909958231 : Int) = (2627336321875000000 : Int) * 1 * (42090215855909958231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P00AtanMagnitude) = N3.frac (2627336321875000000) (42090215855909958231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P00AtanReduced = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hInt14 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 42090215855909958231 = (2627336321875000000 : Int) * 42090215855909958231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P00AtanMagnitude) = q11EdgeS001G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P00AtanIndex_exact : atIdx q11EdgeS001G036082P00AtanReduced = q11EdgeS001G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P00AtanReduced = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (42090215855909958231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42090215855909958230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 42090215855909958231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21071525280909958230 rfl
  have hBridge13 : q11EdgeS001G036082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P00AtanIndex]
theorem q11EdgeS001G036082P00AtanRatio_exact : (q11EdgeS001G036082P00AtanReduced - (q11EdgeS001G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P00AtanReduced * ((q11EdgeS001G036082P00AtanIndex : Rat) / 4)) = q11EdgeS001G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P00AtanReduced = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 42090215855909958231) * (42090215855909958231 : Int) = (2627336321875000000 : Int) * 42090215855909958231 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P00AtanReduced - ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (42090215855909958231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 42090215855909958231 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P00AtanReduced * ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P00AtanReduced * ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (42090215855909958231 : Int) = (2627336321875000000 : Int) * 42090215855909958231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P00AtanReduced - ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P00AtanReduced * ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (42090215855909958231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P00AtanRatio = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hInt35 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (42090215855909958231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 42090215855909958231 = (2627336321875000000 : Int) * 42090215855909958231 := rfl
  have hBridge38 : ((q11EdgeS001G036082P00AtanReduced - ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P00AtanReduced * ((q11EdgeS001G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P00AtanDown_exact : rdn q11EdgeS001G036082P00AtanRatio = q11EdgeS001G036082P00AtanDown := by
  have hBridge1 : q11EdgeS001G036082P00AtanRatio = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hInt2 : 0 < (42090215855909958231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68633215041 : Int) * 42090215855909958231 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19013892398449047529 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((68633215041 : Int)+1) * 42090215855909958231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23076323457460910701 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P00AtanRatio) = N3.frac (68633215041) 1099511627776 := root129_rdn_cert (68633215041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68633215041 : Int) * 1099511627776 = (68633215041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P00AtanRatio) = q11EdgeS001G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P00AtanUp_exact : rup q11EdgeS001G036082P00AtanRatio = q11EdgeS001G036082P00AtanUp := by
  have hBridge1 : q11EdgeS001G036082P00AtanRatio = N3.frac (2627336321875000000) (42090215855909958231) := rfl
  have hInt2 : 0 < (42090215855909958231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68633215042 : Int)-1) * 42090215855909958231 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19013892398449047528 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (68633215042 : Int) * 42090215855909958231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23076323457460910702 rfl
  have hBridge5 : (rup q11EdgeS001G036082P00AtanRatio) = N3.frac (68633215042) 1099511627776 := root129_rup_cert (68633215042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P00AtanUp = N3.frac (34316607521) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68633215042 : Int) * 549755813888 = (34316607521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P00AtanRatio) = q11EdgeS001G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P00AtanH0 : Rat := ((992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G036082P00AtanH1 : Rat := ((820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G036082P00AtanH2 : Rat := ((135669724182463211428103134921983441170017037184983541501029068626513853277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G036082P00AtanH3 : Rat := ((16027952292904450122316924539614235877450465388295 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G036082P00AtanH4 : Rat := ((13255789351899143584082807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P00AtanP1 : Rat := ((4710518206864148631681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P00AtanP2 : Rat := ((22188981777198634161193430626208144596885761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P00AtanP3 : Rat := ((104521602653270980135796036968088852134714875223561389702022394241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P00AtanP4 : Rat := ((492350912308853057295060881004085455919892857793448041653554626974645507947779684549121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P00AtanP5 : Rat := ((2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P00AtanP6 : Rat := ((10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P00AtanH6_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 6 0 = q11EdgeS001G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P00AtanH5_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 5 1 = q11EdgeS001G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4710518206864148631681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH6)) = q11EdgeS001G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 5 0 q11EdgeS001G036082P00AtanH6 q11EdgeS001G036082P00AtanH5 q11EdgeS001G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_724801885f8435e4 : q11EdgeS001G036082P00AtanH4 = N3.frac (13255789351899143584082807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanH4_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 4 2 = q11EdgeS001G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH4 = N3.frac (13255789351899143584082807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_724801885f8435e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4710518206864148631681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4710518206864148631681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH5) = N3.frac (-4710518206864148631681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4710518206864148631681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255789351899143584082807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH5)) = N3.frac (13255789351899143584082807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255789351899143584082807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255789351899143584082807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH5)) = q11EdgeS001G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 4 1 q11EdgeS001G036082P00AtanH5 q11EdgeS001G036082P00AtanH4 q11EdgeS001G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d77362968eb91b8 : q11EdgeS001G036082P00AtanH3 = N3.frac (16027952292904450122316924539614235877450465388295) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanH3_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 3 3 = q11EdgeS001G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH3 = N3.frac (16027952292904450122316924539614235877450465388295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d77362968eb91b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH4 = N3.frac (13255789351899143584082807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_724801885f8435e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4710518206864148631681 : Int) * (13255789351899143584082807 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6937959676497425417658374323553905537827512063 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH4) = N3.frac (-6937959676497425417658374323553905537827512063) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6937959676497425417658374323553905537827512063 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16027952292904450122316924539614235877450465388295 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH4)) = N3.frac (16027952292904450122316924539614235877450465388295) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16027952292904450122316924539614235877450465388295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16027952292904450122316924539614235877450465388295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH4)) = q11EdgeS001G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 3 2 q11EdgeS001G036082P00AtanH4 q11EdgeS001G036082P00AtanH3 q11EdgeS001G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcec0603b6b5f32c : q11EdgeS001G036082P00AtanH2 = N3.frac (135669724182463211428103134921983441170017037184983541501029068626513853277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanH2_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 2 4 = q11EdgeS001G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH2 = N3.frac (135669724182463211428103134921983441170017037184983541501029068626513853277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcec0603b6b5f32c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH3 = N3.frac (16027952292904450122316924539614235877450465388295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d77362968eb91b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4710518206864148631681 : Int) * (16027952292904450122316924539614235877450465388295 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-75499961094476389962154527044256909739844574887823654866921774603573895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH3) = N3.frac (-75499961094476389962154527044256909739844574887823654866921774603573895) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-75499961094476389962154527044256909739844574887823654866921774603573895 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135669724182463211428103134921983441170017037184983541501029068626513853277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH3)) = N3.frac (135669724182463211428103134921983441170017037184983541501029068626513853277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135669724182463211428103134921983441170017037184983541501029068626513853277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135669724182463211428103134921983441170017037184983541501029068626513853277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH3)) = q11EdgeS001G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 2 3 q11EdgeS001G036082P00AtanH3 q11EdgeS001G036082P00AtanH2 q11EdgeS001G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b9db3d73db5b105 : q11EdgeS001G036082P00AtanH1 = N3.frac (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanH1_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 1 5 = q11EdgeS001G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH1 = N3.frac (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b9db3d73db5b105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH2 = N3.frac (135669724182463211428103134921983441170017037184983541501029068626513853277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcec0603b6b5f32c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4710518206864148631681 : Int) * (135669724182463211428103134921983441170017037184983541501029068626513853277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-639074705881730229870121337627393715214073712363653946417815218969036666679529053408510347868637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH2) = N3.frac (-639074705881730229870121337627393715214073712363653946417815218969036666679529053408510347868637) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-639074705881730229870121337627393715214073712363653946417815218969036666679529053408510347868637 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH2)) = N3.frac (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH2)) = q11EdgeS001G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 1 4 q11EdgeS001G036082P00AtanH2 q11EdgeS001G036082P00AtanH1 q11EdgeS001G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a43aad5aa7da2802 : q11EdgeS001G036082P00AtanH0 = N3.frac (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanH0_exact : hsum (-q11EdgeS001G036082P00AtanDown ^ 2) 0 6 = q11EdgeS001G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge8 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (-4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P00AtanH0 = N3.frac (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a43aad5aa7da2802
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P00AtanH1 = N3.frac (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b9db3d73db5b105
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4710518206864148631681 : Int) * (820437784711905191032472992862395382976399019970220354590357573354647484425508024598614872426975849 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1288229040828239352114185233900977984233431967203115910784530111374786531463130403093094238926605157830824816502061090723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH1) = N3.frac (-1288229040828239352114185233900977984233431967203115910784530111374786531463130403093094238926605157830824816502061090723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1288229040828239352114185233900977984233431967203115910784530111374786531463130403093094238926605157830824816502061090723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH1)) = N3.frac (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P00AtanDown ^ 2)) * q11EdgeS001G036082P00AtanH1)) = q11EdgeS001G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P00AtanDown ^ 2) 0 5 q11EdgeS001G036082P00AtanH1 q11EdgeS001G036082P00AtanH0 q11EdgeS001G036082P00AtanH1_exact hBridge33
theorem q11EdgeS001G036082P00AtanP0_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa59c5ea3a5b6e9f : q11EdgeS001G036082P00AtanP1 = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP1_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP1 = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa59c5ea3a5b6e9f
  have hBridge2 : q11EdgeS001G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP0 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4710518206864148631681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4710518206864148631681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP0 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 0 q11EdgeS001G036082P00AtanP0 q11EdgeS001G036082P00AtanP1 q11EdgeS001G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afe827fb7e51ae9f : q11EdgeS001G036082P00AtanP2 = N3.frac (22188981777198634161193430626208144596885761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP2_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP2 = N3.frac (22188981777198634161193430626208144596885761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afe827fb7e51ae9f
  have hBridge2 : q11EdgeS001G036082P00AtanP1 = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa59c5ea3a5b6e9f
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4710518206864148631681 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22188981777198634161193430626208144596885761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP1 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (22188981777198634161193430626208144596885761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22188981777198634161193430626208144596885761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22188981777198634161193430626208144596885761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP1 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 1 q11EdgeS001G036082P00AtanP1 q11EdgeS001G036082P00AtanP2 q11EdgeS001G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_efccc19af132cfe6 : q11EdgeS001G036082P00AtanP3 = N3.frac (104521602653270980135796036968088852134714875223561389702022394241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP3_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP3 = N3.frac (104521602653270980135796036968088852134714875223561389702022394241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efccc19af132cfe6
  have hBridge2 : q11EdgeS001G036082P00AtanP2 = N3.frac (22188981777198634161193430626208144596885761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afe827fb7e51ae9f
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22188981777198634161193430626208144596885761 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (104521602653270980135796036968088852134714875223561389702022394241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP2 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (104521602653270980135796036968088852134714875223561389702022394241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104521602653270980135796036968088852134714875223561389702022394241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (104521602653270980135796036968088852134714875223561389702022394241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP2 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 2 q11EdgeS001G036082P00AtanP2 q11EdgeS001G036082P00AtanP3 q11EdgeS001G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e9afb4eb0234488 : q11EdgeS001G036082P00AtanP4 = N3.frac (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP4_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP4 = N3.frac (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e9afb4eb0234488
  have hBridge2 : q11EdgeS001G036082P00AtanP3 = N3.frac (104521602653270980135796036968088852134714875223561389702022394241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efccc19af132cfe6
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104521602653270980135796036968088852134714875223561389702022394241 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP3 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP3 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 3 q11EdgeS001G036082P00AtanP3 q11EdgeS001G036082P00AtanP4 q11EdgeS001G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_566945d28e53b8df : q11EdgeS001G036082P00AtanP5 = N3.frac (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP5_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP5 = N3.frac (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_566945d28e53b8df
  have hBridge2 : q11EdgeS001G036082P00AtanP4 = N3.frac (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e9afb4eb0234488
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (492350912308853057295060881004085455919892857793448041653554626974645507947779684549121 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP4 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP4 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 4 q11EdgeS001G036082P00AtanP4 q11EdgeS001G036082P00AtanP5 q11EdgeS001G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5688dd2c9bb6d890 : q11EdgeS001G036082P00AtanP6 = N3.frac (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanP6_exact : (q11EdgeS001G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P00AtanP6 = N3.frac (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5688dd2c9bb6d890
  have hBridge2 : q11EdgeS001G036082P00AtanP5 = N3.frac (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_566945d28e53b8df
  have hBridge3 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68633215041 : Int) * (68633215041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4710518206864148631681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P00AtanDown ^ 2) = (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanDown) := pow_two q11EdgeS001G036082P00AtanDown
  have hBridge10 : (q11EdgeS001G036082P00AtanDown ^ 2) = N3.frac (4710518206864148631681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2319227936597026188545732783772164455889736596309374441934448257101494689134060189718678396602098729581302401 : Int) * (4710518206864148631681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P00AtanP5 * (q11EdgeS001G036082P00AtanDown ^ 2)) = N3.frac (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P00AtanP5 * (q11EdgeS001G036082P00AtanDown ^ 2)) = q11EdgeS001G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P00AtanDown ^ 2) 5 q11EdgeS001G036082P00AtanP5 q11EdgeS001G036082P00AtanP6 q11EdgeS001G036082P00AtanP5_exact hBridge19
def q11EdgeS001G036082P00AtanSeries : QI := ⟨((1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Rat) / (5005 * 2 ^ 520)), ((1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G036082P00AtanShifted : QI := ⟨((1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Rat) / (5005 * 2 ^ 520)), ((1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G036082P00AtanPositive : QI := ⟨((494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G036082P00AtanValue : QI := ⟨((1658564545261 : Rat) / 1099511627776), ((1658564545263 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ffdaf5dd1801281 : q11EdgeS001G036082P00AtanSeries.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f95e4c9f151b6199 : q11EdgeS001G036082P00AtanSeries.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanSeries_exact : atser q11EdgeS001G036082P00AtanRatio = q11EdgeS001G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P00AtanRatio q11EdgeS001G036082P00AtanDown q11EdgeS001G036082P00AtanUp q11EdgeS001G036082P00AtanH0 q11EdgeS001G036082P00AtanP6 q11EdgeS001G036082P00AtanSeries
    q11EdgeS001G036082P00AtanDown_exact q11EdgeS001G036082P00AtanUp_exact q11EdgeS001G036082P00AtanH0_exact q11EdgeS001G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00AtanDown = N3.frac (68633215041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P00AtanUp = N3.frac (34316607521) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P00AtanH0 = N3.frac (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a43aad5aa7da2802
  have hBridge7 : q11EdgeS001G036082P00AtanP6 = N3.frac (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5688dd2c9bb6d890
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68633215041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68633215041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (68633215041 : Int) * (992877974022631567665414695987258593632703298272047936529019322156774547945020729529320366773926459944991896393005723859037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (68144407500567684184295349168135158852868558840455429747256502274429963464066172374988543447375886157324501856143554093961150792175517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) = N3.frac (68144407500567684184295349168135158852868558840455429747256502274429963464066172374988543447375886157324501856143554093961150792175517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68633215041 : Int) * (10924765421208263194570132145895359725882867121672600478315564572192285971050252825124735177170365804253594374082563513866029966081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) = N3.frac (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat)) = N3.frac (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((68144407500567684184295349168135158852868558840455429747256502274429963464066172374988543447375886157324501856143554093961150792175517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) - ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat))) = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((68144407500567684184295349168135158852868558840455429747256502274429963464066172374988543447375886157324501856143554093961150792175517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (749801774426267669879057503125023009550569632739384300225911600740594331852459502764203717062910950135969855173596378735707819926987209024321 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1070959937967102218308205429057070445793987481979280445845812732562587171493525881434905676368432120476004409978936147753251444830054509519603283771203320972481 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) + ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat))) = N3.frac (1070959937967102218308205429057070445793987481979280445845812732562587171493525881434905676368432120476004409978936147753251444830054509519603283771203320972481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34316607521 : Int) * 1099511627776 - (68633215041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P00AtanUp - q11EdgeS001G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1070959937967102218308205429057070445793987481979280445845812732562587171493525881434905676368432120476004409978936147753251444830054509519603283771203320972481 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) + ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P00AtanUp - q11EdgeS001G036082P00AtanDown)) = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P00AtanSeries.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ffdaf5dd1801281
  have hBridge52 : q11EdgeS001G036082P00AtanSeries.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f95e4c9f151b6199
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) - ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat))) = q11EdgeS001G036082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanH0) + ((q11EdgeS001G036082P00AtanDown * q11EdgeS001G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P00AtanUp - q11EdgeS001G036082P00AtanDown)) = q11EdgeS001G036082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bc96a4f9cca09012 : q11EdgeS001G036082P00AtanShifted.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c704d1d385dab08 : q11EdgeS001G036082P00AtanShifted.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanShifted_exact : atanS q11EdgeS001G036082P00AtanReduced = q11EdgeS001G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P00AtanReduced q11EdgeS001G036082P00AtanRatio q11EdgeS001G036082P00AtanIndex q11EdgeS001G036082P00AtanSeries q11EdgeS001G036082P00AtanShifted
    q11EdgeS001G036082P00AtanIndex_exact q11EdgeS001G036082P00AtanRatio_exact q11EdgeS001G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00AtanSeries.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ffdaf5dd1801281
  have hBridge5 : q11EdgeS001G036082P00AtanSeries.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f95e4c9f151b6199
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P00AtanSeries.lo) = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P00AtanSeries.hi) = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P00AtanShifted.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc96a4f9cca09012
  have hBridge17 : q11EdgeS001G036082P00AtanShifted.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c704d1d385dab08
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P00AtanSeries.lo) = q11EdgeS001G036082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P00AtanSeries.hi) = q11EdgeS001G036082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_87cd0e81e4a55630 : q11EdgeS001G036082P00AtanPositive.lo = N3.frac (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55bc954aae52fed2 : q11EdgeS001G036082P00AtanPositive.hi = N3.frac (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P00AtanPositive_exact : atanP q11EdgeS001G036082P00AtanMagnitude = q11EdgeS001G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P00AtanMagnitude q11EdgeS001G036082P00AtanReduced q11EdgeS001G036082P00AtanShifted q11EdgeS001G036082P00AtanPositive
    q11EdgeS001G036082P00AtanReduced_exact q11EdgeS001G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00AtanMagnitude = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (42090215855909958231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39462879534034958230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P00AtanShifted.lo = N3.frac (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc96a4f9cca09012
  have hBridge24 : q11EdgeS001G036082P00AtanShifted.hi = N3.frac (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c704d1d385dab08
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1070959937982726569802536970175135339929102279339552179549850913172637252076450866987698603297134252521837187294591081543514084977646226637878121639161303303361 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P00AtanShifted.hi) = N3.frac (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1070959937967101640960839120830964638919710075711563091907195523236675997541593311177270149974614992039142271537504543056462961160842883024581939991052372245311 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P00AtanShifted.lo) = N3.frac (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P00AtanPositive.lo = N3.frac (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87cd0e81e4a55630
  have hBridge46 : q11EdgeS001G036082P00AtanPositive.hi = N3.frac (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bc954aae52fed2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P00AtanShifted.hi) = q11EdgeS001G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P00AtanShifted.lo) = q11EdgeS001G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P00AtanValue_exact : atanI q11EdgeS001G036082P00AtanArgument = q11EdgeS001G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P00AtanArgument q11EdgeS001G036082P00AtanMagnitude q11EdgeS001G036082P00AtanPositive q11EdgeS001G036082P00AtanValue
    q11EdgeS001G036082P00AtanMagnitude_exact q11EdgeS001G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00AtanArgument = N3.frac (42090215855909958231) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (42090215855909958231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42090215855909958231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P00AtanPositive.lo = N3.frac (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87cd0e81e4a55630
  have hBridge10 : q11EdgeS001G036082P00AtanPositive.hi = N3.frac (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bc954aae52fed2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1658564545261 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72785941465284899379800630808777704981878594591031092293062652798952294533507429186390964567570109476682797962253465627328769252942432163569459433586456568901416527748661248 rfl
  have hInt13 : (494270237564039020877860435459877994249917028022255089246302147316777815886552004068094737736340337376124915460637258591866765199237875147915075838957955481151452450075249923 : Int) * 1099511627776 < ((1658564545261 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254880458385118901808519657843664970155007274217879693134214813147470698486600493757424371674252896654120959118915297480693878127300695681068726178110081031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P00AtanPositive.lo) = N3.frac (1658564545261) 1099511627776 := root129_rdn_cert (1658564545261 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1658564545263 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72798051118489463004838913466163434550905573353247396183682775448927761616695790965718493199537073759932423695875419283535544933145033404500601279885664447319828135344603135 rfl
  have hInt17 : (494270237564337042746138817381008269119227468798631718508725456626336767521338720144821413960186437836842659205694612347936035217111434105005180333490643346671068243856388861 : Int) * 1099511627776 ≤ (1658564545263 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254868348731914338183481375186279240585980295455663389243594690497495231403412131978096843042285932370871333385293343824487102447098094440137584331810873152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G036082P00AtanPositive.hi) = N3.frac (1658564545263) 1099511627776 := root129_rup_cert (1658564545263 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P00AtanValue.lo = N3.frac (1658564545261) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P00AtanValue.hi = N3.frac (1658564545263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658564545261 : Int) * 1099511627776 = (1658564545261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P00AtanPositive.lo) = q11EdgeS001G036082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658564545263 : Int) * 1099511627776 = (1658564545263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P00AtanPositive.hi) = q11EdgeS001G036082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P00 : EV := ⟨⟨((-164749997001 : Rat) / 549755813888), ((-20593749625 : Rat) / 68719476736)⟩, ⟨((1685109976759 : Rat) / 2199023255552), ((210638747095 : Rat) / 274877906944)⟩, ⟨((1658564545261 : Rat) / 1099511627776), ((1658564545263 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P00AtU_exact : edge q11EdgeS001G036082P00U q11EdgeS001G036082Y = q11EdgeS001G036082P00 := by
  refine q11Edge082_exact q11EdgeS001G036082P00U q11EdgeS001G036082Y q11EdgeS001G036082P00LogArgument q11EdgeS001G036082P00AtanArgument q11EdgeS001G036082P00LogValue q11EdgeS001G036082P00AtanValue q11EdgeS001G036082P00
    q11EdgeS001G036082P00LogArgument_exact q11EdgeS001G036082P00AtanArgument_exact q11EdgeS001G036082P00LogValue_exact q11EdgeS001G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P00U = N3.frac (42090215855909958231) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (42090215855909958231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42090215855909958231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P00LogValue.lo = N3.frac (1685109976759) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082P00LogValue.hi = N3.frac (210638747095) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1685109976759 : Int) * (2199023255552 : Int) = (1685109976759 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) = N3.frac (1685109976759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (210638747095 : Int) * (274877906944 : Int) = (210638747095 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) = N3.frac (210638747095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P00AtanValue.lo = N3.frac (1658564545261) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P00AtanValue.hi = N3.frac (1658564545263) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1685109976759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513913278793 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-513913278793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (42090215855909958231 : Int) * (-513913278793 : Int) * (43097877039446460548450877440000 : Int) = (-21630720835615803481072888095183 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (-21630720835615803481072888095183) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1658564545261 : Int) * (538723462993080756855635968 : Int) = (108940171798457942547109375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.lo) = N3.frac (108940171798457942547109375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21630720835615803481072888095183 : Int) * 538723462993080756855635968 + (108940171798457942547109375 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (-12915507091739168077304138095183 : Int) * 43097877039446460548450877440000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.lo)) = N3.frac (-12915507091739168077304138095183) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((210638747095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64239159849 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-64239159849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (42090215855909958231 : Int) * (-64239159849 : Int) * (5387234629930807568556359680000 : Int) = (-2703840104446714158152122267119 : Int) * 19598645412518845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2703840104446714158152122267119) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1658564545263 : Int) * (538723462993080756855635968 : Int) = (108940171798589309363203125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.hi) = N3.frac (108940171798589309363203125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2703840104446714158152122267119 : Int) * 538723462993080756855635968 + (108940171798589309363203125 : Int) * 5387234629930807568556359680000) * (5387234629930807568556359680000 : Int) = (-1614438386460821064520091017119 : Int) * 5387234629930807568556359680000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.hi)) = N3.frac (-1614438386460821064520091017119) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-329499994002 : Int) * 43097877039446460548450877440000 ≤ (-12915507091739168077304138095183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5937812621964668016284760276992 rfl
  have hInt80 : (-12915507091739168077304138095183 : Int) * 1099511627776 < ((-329499994002 : Int)+1) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37160064417481792532166117163007 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.lo))) = N3.frac (-329499994002) 1099511627776 := root129_rdn_cert (-329499994002 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5387234629930807568556359680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-329499994000 : Int)-1) * 5387234629930807568556359680000 < (-1614438386460821064520091017119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2584220584451516302211107782655 rfl
  have hInt84 : (-1614438386460821064520091017119 : Int) * 1099511627776 ≤ (-329499994000 : Int) * 5387234629930807568556359680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2803014045479291266345251897344 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.hi))) = N3.frac (-329499994000) 1099511627776 := root129_rup_cert (-329499994000 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P00.g.lo = N3.frac (-164749997001) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-329499994002 : Int) * 549755813888 = (-164749997001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.lo))) = q11EdgeS001G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P00.g.hi = N3.frac (-20593749625) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-329499994000 : Int) * 68719476736 = (-20593749625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P00AtanValue.hi))) = q11EdgeS001G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P00.l.lo = N3.frac (1685109976759) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1685109976759 : Int) * 2199023255552 = (1685109976759 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.lo) = q11EdgeS001G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P00.l.hi = N3.frac (210638747095) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (210638747095 : Int) * 274877906944 = (210638747095 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P00LogValue.hi) = q11EdgeS001G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P00.a.lo = N3.frac (1658564545261) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658564545261 : Int) * 1099511627776 = (1658564545261 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P00AtanValue.lo = q11EdgeS001G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P00.a.hi = N3.frac (1658564545263) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658564545263 : Int) * 1099511627776 = (1658564545263 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P00AtanValue.hi = q11EdgeS001G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P00_exact : edge (q11EdgeS001G036082X - pinnedEdge 0) q11EdgeS001G036082Y = q11EdgeS001G036082P00 := by
  rw [q11EdgeS001G036082P00U_exact]
  exact q11EdgeS001G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
