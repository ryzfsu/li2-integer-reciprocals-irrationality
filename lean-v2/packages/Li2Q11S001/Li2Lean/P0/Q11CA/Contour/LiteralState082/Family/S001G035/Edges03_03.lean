/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P03U : Rat := ((2223493364377973329551 : Rat) / 1254201026344203651250)
def q11EdgeS001G035082P03LogArgument : Rat := ((4971460994247426835594287286979868849861601 : Rat) / 1573020214482853821219868518533831626562500)
def q11EdgeS001G035082P03AtanArgument : Rat := ((2223493364377973329551 : Rat) / 165946536012500000000)
theorem q11EdgeS001G035082P03U_exact : q11EdgeS001G035082X - pinnedEdge 3 = q11EdgeS001G035082P03U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (20 : Int) * 5016804105376814605000) * (1254201026344203651250 : Int) = (2223493364377973329551 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 3) = N3.frac (2223493364377973329551) (1254201026344203651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P03U = N3.frac (2223493364377973329551) (1254201026344203651250) := rfl
  have hInt9 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2223493364377973329551 : Int) * 1254201026344203651250 = (2223493364377973329551 : Int) * 1254201026344203651250 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 3) = q11EdgeS001G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P03LogArgument_exact : q11EdgeS001G035082P03U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P03LogArgument := by
  have hBridge1 : q11EdgeS001G035082P03U = N3.frac (2223493364377973329551) (1254201026344203651250) := rfl
  have hInt2 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2223493364377973329551 : Int) * (2223493364377973329551 : Int) * (1573020214482853821219868518533831626562500 : Int) = (4943922741432878876194131036979868849861601 : Int) * 1254201026344203651250 * 1254201026344203651250 := rfl
  have hBridge6 : (q11EdgeS001G035082P03U * q11EdgeS001G035082P03U) = N3.frac (4943922741432878876194131036979868849861601) (1573020214482853821219868518533831626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03U ^ 2) = (q11EdgeS001G035082P03U * q11EdgeS001G035082P03U) := pow_two q11EdgeS001G035082P03U
  have hBridge8 : (q11EdgeS001G035082P03U ^ 2) = N3.frac (4943922741432878876194131036979868849861601) (1573020214482853821219868518533831626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4943922741432878876194131036979868849861601 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 1573020214482853821219868518533831626562500) * (1573020214482853821219868518533831626562500 : Int) = (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P03U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P03LogArgument = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := rfl
  have hInt23 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 = (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 := rfl
  have hBridge26 : ((q11EdgeS001G035082P03U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P03AtanArgument_exact : q11EdgeS001G035082P03U / q11EdgeS001G035082Y = q11EdgeS001G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P03U = N3.frac (2223493364377973329551) (1254201026344203651250) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2223493364377973329551 : Int) * 1003360821075362921 * (165946536012500000000 : Int) = (2223493364377973329551 : Int) * 1254201026344203651250 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P03U / q11EdgeS001G035082Y) = N3.frac (2223493364377973329551) (165946536012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P03AtanArgument = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hInt10 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2223493364377973329551 : Int) * 165946536012500000000 = (2223493364377973329551 : Int) * 165946536012500000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P03U / q11EdgeS001G035082Y) = q11EdgeS001G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P03LogK : Int := 2
def q11EdgeS001G035082P03LogDown : Rat := ((868739498685 : Rat) / 1099511627776)
def q11EdgeS001G035082P03LogUp : Rat := ((434369749343 : Rat) / 549755813888)
def q11EdgeS001G035082P03LogY : Rat := ((-230772129091 : Rat) / 1968251126461)
theorem q11EdgeS001G035082P03LogK_exact : logRed q11EdgeS001G035082P03LogArgument = q11EdgeS001G035082P03LogK := by
  have hBridge1 : q11EdgeS001G035082P03LogArgument = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := rfl
  have hInt2 : (1573020214482853821219868518533831626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (617604871834749984587297305378927830573401 : Int) * 4971460994247426835594287286979868849861601 + (-1951912951858069481687102584833956925990766 : Int) * 1573020214482853821219868518533831626562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P03LogArgument.num = (4971460994247426835594287286979868849861601 : Int) ∧ q11EdgeS001G035082P03LogArgument.den = (1573020214482853821219868518533831626562500 : Nat) := N3.canonical hInt2 (617604871834749984587297305378927830573401) (-1951912951858069481687102584833956925990766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4971460994247426835594287286979868849861601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4971460994247426835594287286979868849861601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4971460994247426835594287286979868849861601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573020214482853821219868518533831626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573020214482853821219868518533831626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573020214482853821219868518533831626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3146040428965707642439737037067663253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4971460994247426835594287286979868849861601 : Int) * 1 * (3146040428965707642439737037067663253125000 : Int) = (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P03LogArgument / pow2z (1 : Int)) = N3.frac (4971460994247426835594287286979868849861601) (3146040428965707642439737037067663253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3146040428965707642439737037067663253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3146040428965707642439737037067663253124999 rfl
  have hInt41 : (4 : Int) * 3146040428965707642439737037067663253125000 < (4971460994247426835594287286979868849861601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330221266879449937023913712668953537084802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4971460994247426835594287286979868849861601 : Int) - (Nat.log2 1573020214482853821219868518533831626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G035082P03LogDown_exact : rdn (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK) = q11EdgeS001G035082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogArgument = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := rfl
  have hInt10 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4971460994247426835594287286979868849861601 : Int) * 1 * (6292080857931415284879474074135326506250000 : Int) = (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK) = N3.frac (4971460994247426835594287286979868849861601) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6292080857931415284879474074135326506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868739498685 : Int) * 6292080857931415284879474074135326506250000 ≤ (4971460994247426835594287286979868849861601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5057231404998783423040376165908348546179376 rfl
  have hInt18 : (4971460994247426835594287286979868849861601 : Int) * 1099511627776 < ((868739498685 : Int)+1) * 6292080857931415284879474074135326506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234849452932631861839097908226977960070623 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK)) = N3.frac (868739498685) 1099511627776 := root129_rdn_cert (868739498685 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P03LogDown = N3.frac (868739498685) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868739498685 : Int) * 1099511627776 = (868739498685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK)) = q11EdgeS001G035082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P03LogUp_exact : rup (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK) = q11EdgeS001G035082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogArgument = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := rfl
  have hInt10 : (1573020214482853821219868518533831626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4971460994247426835594287286979868849861601 : Int) * 1 * (6292080857931415284879474074135326506250000 : Int) = (4971460994247426835594287286979868849861601 : Int) * 1573020214482853821219868518533831626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK) = N3.frac (4971460994247426835594287286979868849861601) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6292080857931415284879474074135326506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868739498686 : Int)-1) * 6292080857931415284879474074135326506250000 < (4971460994247426835594287286979868849861601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5057231404998783423040376165908348546179375 rfl
  have hInt18 : (4971460994247426835594287286979868849861601 : Int) * 1099511627776 ≤ (868739498686 : Int) * 6292080857931415284879474074135326506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1234849452932631861839097908226977960070624 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK)) = N3.frac (868739498686) 1099511627776 := root129_rup_cert (868739498686 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P03LogUp = N3.frac (434369749343) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868739498686 : Int) * 549755813888 = (434369749343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P03LogArgument / pow2z q11EdgeS001G035082P03LogK)) = q11EdgeS001G035082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P03LogY_exact : logCoordinate q11EdgeS001G035082P03LogDown = q11EdgeS001G035082P03LogY := by
  have hBridge1 : q11EdgeS001G035082P03LogDown = N3.frac (868739498685) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((868739498685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230772129091 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P03LogDown - (1 : Rat)) = N3.frac (-230772129091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((868739498685 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968251126461 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P03LogDown + (1 : Rat)) = N3.frac (1968251126461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230772129091 : Int) * 1099511627776 * (1968251126461 : Int) = (-230772129091 : Int) * 1099511627776 * (1968251126461 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P03LogDown - (1 : Rat)) / (q11EdgeS001G035082P03LogDown + (1 : Rat))) = N3.frac (-230772129091) (1968251126461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P03LogDown = ((q11EdgeS001G035082P03LogDown - (1 : Rat)) / (q11EdgeS001G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P03LogDown = N3.frac (-230772129091) (1968251126461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt23 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230772129091 : Int) * 1968251126461 = (-230772129091 : Int) * 1968251126461 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P03LogDown = q11EdgeS001G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P03LogH0 : Rat := ((433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724 : Rat) / 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495)
def q11EdgeS001G035082P03LogH1 : Rat := ((37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709 : Rat) / 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095)
def q11EdgeS001G035082P03LogH2 : Rat := ((5813096643897785522712277660590382429738322263048494315227259141170812990624 : Rat) / 28779831767493453500073546378847839554106097805462268536722083173739269116695)
def q11EdgeS001G035082P03LogH3 : Rat := ((1501854131498322136723150394317202767427278202578079 : Rat) / 10400525168056777114986851594271723965829622368812613)
def q11EdgeS001G035082P03LogH4 : Rat := ((43093439445051688074606260 : Rat) / 383527237184684546024067579)
def q11EdgeS001G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P03LogP1 : Rat := ((53255775565193168486281 : Rat) / 3874012496814995414384521)
def q11EdgeS001G035082P03LogP2 : Rat := ((2836177631050225744328260749111622092885210961 : Rat) / 15007972825478754855680882531416629099321244399441)
def q11EdgeS001G035082P03LogP3 : Rat := ((151042839382232057622344930752802545961865737401881121346227719326041 : Rat) / 58141074277764552525401103795652201119406258192853067750953703381291452761)
def q11EdgeS001G035082P03LogP4 : Rat := ((8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521 : Rat) / 225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481)
def q11EdgeS001G035082P03LogP5 : Rat := ((428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401 : Rat) / 872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601)
def q11EdgeS001G035082P03LogP6 : Rat := ((22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681 : Rat) / 3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121)
theorem q11EdgeS001G035082P03LogH6_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 6 0 = q11EdgeS001G035082P03LogH6 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P03LogH5_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 5 1 = q11EdgeS001G035082P03LogH5 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3874012496814995414384521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH6)) = q11EdgeS001G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 5 0 q11EdgeS001G035082P03LogH6 q11EdgeS001G035082P03LogH5 q11EdgeS001G035082P03LogH6_exact hBridge32
theorem q11EdgeS001G035082P03LogH4_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 4 2 = q11EdgeS001G035082P03LogH4 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH4 = N3.frac (43093439445051688074606260) (383527237184684546024067579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42614137464964949558229731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (1 : Int) * (42614137464964949558229731 : Int) = (53255775565193168486281 : Int) * 3874012496814995414384521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH5) = N3.frac (53255775565193168486281) (42614137464964949558229731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42614137464964949558229731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383527237184684546024067579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42614137464964949558229731 + (53255775565193168486281 : Int) * 9) * (383527237184684546024067579 : Int) = (43093439445051688074606260 : Int) * 9 * 42614137464964949558229731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH5)) = N3.frac (43093439445051688074606260) (383527237184684546024067579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383527237184684546024067579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383527237184684546024067579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43093439445051688074606260 : Int) * 383527237184684546024067579 = (43093439445051688074606260 : Int) * 383527237184684546024067579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH5)) = q11EdgeS001G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 4 1 q11EdgeS001G035082P03LogH5 q11EdgeS001G035082P03LogH4 q11EdgeS001G035082P03LogH5_exact hBridge32
theorem q11EdgeS001G035082P03LogH3_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 3 3 = q11EdgeS001G035082P03LogH3 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH3 = N3.frac (1501854131498322136723150394317202767427278202578079) (10400525168056777114986851594271723965829622368812613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH4 = N3.frac (43093439445051688074606260) (383527237184684546024067579) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383527237184684546024067579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485789309722396730712407370610246280832803195544659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (43093439445051688074606260 : Int) * (1485789309722396730712407370610246280832803195544659 : Int) = (2294974539417915144391860529565212370639286719060 : Int) * 3874012496814995414384521 * 383527237184684546024067579 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH4) = N3.frac (2294974539417915144391860529565212370639286719060) (1485789309722396730712407370610246280832803195544659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1485789309722396730712407370610246280832803195544659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10400525168056777114986851594271723965829622368812613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1485789309722396730712407370610246280832803195544659 + (2294974539417915144391860529565212370639286719060 : Int) * 7) * (10400525168056777114986851594271723965829622368812613 : Int) = (1501854131498322136723150394317202767427278202578079 : Int) * 7 * 1485789309722396730712407370610246280832803195544659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH4)) = N3.frac (1501854131498322136723150394317202767427278202578079) (10400525168056777114986851594271723965829622368812613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10400525168056777114986851594271723965829622368812613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10400525168056777114986851594271723965829622368812613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1501854131498322136723150394317202767427278202578079 : Int) * 10400525168056777114986851594271723965829622368812613 = (1501854131498322136723150394317202767427278202578079 : Int) * 10400525168056777114986851594271723965829622368812613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH4)) = q11EdgeS001G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 3 2 q11EdgeS001G035082P03LogH4 q11EdgeS001G035082P03LogH3 q11EdgeS001G035082P03LogH4_exact hBridge32
theorem q11EdgeS001G035082P03LogH2_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 2 4 = q11EdgeS001G035082P03LogH2 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH2 = N3.frac (5813096643897785522712277660590382429738322263048494315227259141170812990624) (28779831767493453500073546378847839554106097805462268536722083173739269116695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH3 = N3.frac (1501854131498322136723150394317202767427278202578079) (10400525168056777114986851594271723965829622368812613) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10400525168056777114986851594271723965829622368812613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5755966353498690700014709275769567910821219561092453707344416634747853823339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (1501854131498322136723150394317202767427278202578079 : Int) * (5755966353498690700014709275769567910821219561092453707344416634747853823339 : Int) = (11426058079818964539513676964162903783420540391208121576568501284591833457 : Int) * 3874012496814995414384521 * 10400525168056777114986851594271723965829622368812613 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH3) = N3.frac (11426058079818964539513676964162903783420540391208121576568501284591833457) (5755966353498690700014709275769567910821219561092453707344416634747853823339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5755966353498690700014709275769567910821219561092453707344416634747853823339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28779831767493453500073546378847839554106097805462268536722083173739269116695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5755966353498690700014709275769567910821219561092453707344416634747853823339 + (11426058079818964539513676964162903783420540391208121576568501284591833457 : Int) * 5) * (28779831767493453500073546378847839554106097805462268536722083173739269116695 : Int) = (5813096643897785522712277660590382429738322263048494315227259141170812990624 : Int) * 5 * 5755966353498690700014709275769567910821219561092453707344416634747853823339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH3)) = N3.frac (5813096643897785522712277660590382429738322263048494315227259141170812990624) (28779831767493453500073546378847839554106097805462268536722083173739269116695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28779831767493453500073546378847839554106097805462268536722083173739269116695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28779831767493453500073546378847839554106097805462268536722083173739269116695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5813096643897785522712277660590382429738322263048494315227259141170812990624 : Int) * 28779831767493453500073546378847839554106097805462268536722083173739269116695 = (5813096643897785522712277660590382429738322263048494315227259141170812990624 : Int) * 28779831767493453500073546378847839554106097805462268536722083173739269116695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH3)) = q11EdgeS001G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 2 3 q11EdgeS001G035082P03LogH3 q11EdgeS001G035082P03LogH2 q11EdgeS001G035082P03LogH3_exact hBridge32
theorem q11EdgeS001G035082P03LogH1_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 1 5 = q11EdgeS001G035082P03LogH1 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH1 = N3.frac (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709) (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH2 = N3.frac (5813096643897785522712277660590382429738322263048494315227259141170812990624) (28779831767493453500073546378847839554106097805462268536722083173739269116695) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28779831767493453500073546378847839554106097805462268536722083173739269116695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (5813096643897785522712277660590382429738322263048494315227259141170812990624 : Int) * (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) = (309580970206198099677378165687474979096853488183292956513410914739656151254066679334016968725629344 : Int) * 3874012496814995414384521 * 28779831767493453500073546378847839554106097805462268536722083173739269116695 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH2) = N3.frac (309580970206198099677378165687474979096853488183292956513410914739656151254066679334016968725629344) (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 + (309580970206198099677378165687474979096853488183292956513410914739656151254066679334016968725629344 : Int) * 3) * (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) = (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709 : Int) * 3 * 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH2)) = N3.frac (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709) (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709 : Int) * 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 = (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709 : Int) * 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH2)) = q11EdgeS001G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 1 4 q11EdgeS001G035082P03LogH2 q11EdgeS001G035082P03LogH1 q11EdgeS001G035082P03LogH2_exact hBridge32
theorem q11EdgeS001G035082P03LogH0_exact : hsum (q11EdgeS001G035082P03LogY ^ 2) 0 6 = q11EdgeS001G035082P03LogH0 := by
  have hBridge1 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt2 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge6 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge8 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P03LogH0 = N3.frac (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724) (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P03LogH1 = N3.frac (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709) (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095) := rfl
  have hInt19 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53255775565193168486281 : Int) * (37474056944707143557925706218801681549093242480084702977126953893385127132292831321529901414309188709 : Int) * (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) = (1995709966164592058827944061968559005133655079784090672777564433420976376516328773184902530816233829265017362601226706601229 : Int) * 3874012496814995414384521 * 111493427923502836374744984159342619709989166975704230061840628935936412943116293926587653336750678095 := rfl
  have hBridge23 : ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH1) = N3.frac (1995709966164592058827944061968559005133655079784090672777564433420976376516328773184902530816233829265017362601226706601229) (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 + (1995709966164592058827944061968559005133655079784090672777564433420976376516328773184902530816233829265017362601226706601229 : Int) * 1) * (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) = (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724 : Int) * 1 * 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH1)) = N3.frac (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724) (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724 : Int) * 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 = (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724 : Int) * 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P03LogY ^ 2) * q11EdgeS001G035082P03LogH1)) = q11EdgeS001G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 0 5 q11EdgeS001G035082P03LogH1 q11EdgeS001G035082P03LogH0 q11EdgeS001G035082P03LogH1_exact hBridge32
theorem q11EdgeS001G035082P03LogP0_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P03LogP0 := by
  have hBridge1 : q11EdgeS001G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P03LogP1_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P03LogP1 := by
  have hBridge1 : q11EdgeS001G035082P03LogP1 = N3.frac (53255775565193168486281) (3874012496814995414384521) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53255775565193168486281 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP0 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53255775565193168486281 : Int) * 3874012496814995414384521 = (53255775565193168486281 : Int) * 3874012496814995414384521 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP0 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 0 q11EdgeS001G035082P03LogP0 q11EdgeS001G035082P03LogP1 q11EdgeS001G035082P03LogP0_exact hBridge19
theorem q11EdgeS001G035082P03LogP2_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P03LogP2 := by
  have hBridge1 : q11EdgeS001G035082P03LogP2 = N3.frac (2836177631050225744328260749111622092885210961) (15007972825478754855680882531416629099321244399441) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP1 = N3.frac (53255775565193168486281) (3874012496814995414384521) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15007972825478754855680882531416629099321244399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53255775565193168486281 : Int) * (53255775565193168486281 : Int) * (15007972825478754855680882531416629099321244399441 : Int) = (2836177631050225744328260749111622092885210961 : Int) * 3874012496814995414384521 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP1 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (2836177631050225744328260749111622092885210961) (15007972825478754855680882531416629099321244399441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15007972825478754855680882531416629099321244399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15007972825478754855680882531416629099321244399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2836177631050225744328260749111622092885210961 : Int) * 15007972825478754855680882531416629099321244399441 = (2836177631050225744328260749111622092885210961 : Int) * 15007972825478754855680882531416629099321244399441 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP1 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 1 q11EdgeS001G035082P03LogP1 q11EdgeS001G035082P03LogP2 q11EdgeS001G035082P03LogP1_exact hBridge19
theorem q11EdgeS001G035082P03LogP3_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P03LogP3 := by
  have hBridge1 : q11EdgeS001G035082P03LogP3 = N3.frac (151042839382232057622344930752802545961865737401881121346227719326041) (58141074277764552525401103795652201119406258192853067750953703381291452761) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP2 = N3.frac (2836177631050225744328260749111622092885210961) (15007972825478754855680882531416629099321244399441) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (15007972825478754855680882531416629099321244399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58141074277764552525401103795652201119406258192853067750953703381291452761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2836177631050225744328260749111622092885210961 : Int) * (53255775565193168486281 : Int) * (58141074277764552525401103795652201119406258192853067750953703381291452761 : Int) = (151042839382232057622344930752802545961865737401881121346227719326041 : Int) * 15007972825478754855680882531416629099321244399441 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP2 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (151042839382232057622344930752802545961865737401881121346227719326041) (58141074277764552525401103795652201119406258192853067750953703381291452761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58141074277764552525401103795652201119406258192853067750953703381291452761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58141074277764552525401103795652201119406258192853067750953703381291452761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151042839382232057622344930752802545961865737401881121346227719326041 : Int) * 58141074277764552525401103795652201119406258192853067750953703381291452761 = (151042839382232057622344930752802545961865737401881121346227719326041 : Int) * 58141074277764552525401103795652201119406258192853067750953703381291452761 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP2 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 2 q11EdgeS001G035082P03LogP2 q11EdgeS001G035082P03LogP3 q11EdgeS001G035082P03LogP2_exact hBridge19
theorem q11EdgeS001G035082P03LogP4_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P03LogP4 := by
  have hBridge1 : q11EdgeS001G035082P03LogP4 = N3.frac (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521) (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP3 = N3.frac (151042839382232057622344930752802545961865737401881121346227719326041) (58141074277764552525401103795652201119406258192853067750953703381291452761) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (58141074277764552525401103795652201119406258192853067750953703381291452761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151042839382232057622344930752802545961865737401881121346227719326041 : Int) * (53255775565193168486281 : Int) * (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 : Int) = (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521 : Int) * 58141074277764552525401103795652201119406258192853067750953703381291452761 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP3 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521) (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521 : Int) * 225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 = (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521 : Int) * 225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP3 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 3 q11EdgeS001G035082P03LogP3 q11EdgeS001G035082P03LogP4 q11EdgeS001G035082P03LogP3_exact hBridge19
theorem q11EdgeS001G035082P03LogP5_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P03LogP5 := by
  have hBridge1 : q11EdgeS001G035082P03LogP5 = N3.frac (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401) (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP4 = N3.frac (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521) (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8043903554869670426130799140924699220740891393339743740869713301781814241439899269474543521 : Int) * (53255775565193168486281 : Int) * (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 : Int) = (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401 : Int) * 225239248330308760353020170018873979212099327223644909215839654416033157460840997831490208761112481 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP4 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401) (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401 : Int) * 872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 = (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401 : Int) * 872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP4 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 4 q11EdgeS001G035082P03LogP4 q11EdgeS001G035082P03LogP5 q11EdgeS001G035082P03LogP4_exact hBridge19
theorem q11EdgeS001G035082P03LogP6_exact : (q11EdgeS001G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P03LogP6 := by
  have hBridge1 : q11EdgeS001G035082P03LogP6 = N3.frac (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681) (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121) := rfl
  have hBridge2 : q11EdgeS001G035082P03LogP5 = N3.frac (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401) (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601) := rfl
  have hBridge3 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hInt4 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge8 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge10 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge9.trans hBridge8
  have hInt11 : (872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428384322386198659713024279445633626962672584408817266728141028769167660673587641528496618838922379647215025935401 : Int) * (53255775565193168486281 : Int) * (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 : Int) = (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681 : Int) * 872579662804832227674487527892117465771503283355213091329319981118752853398629407426534754598046936508934316116193866306601 * 3874012496814995414384521 := rfl
  have hBridge15 : (q11EdgeS001G035082P03LogP5 * (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681) (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681 : Int) * 3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 = (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681 : Int) * 3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 := rfl
  have hBridge19 : (q11EdgeS001G035082P03LogP5 * (q11EdgeS001G035082P03LogY ^ 2)) = q11EdgeS001G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03LogY ^ 2) 5 q11EdgeS001G035082P03LogP5 q11EdgeS001G035082P03LogP6 q11EdgeS001G035082P03LogP5_exact hBridge19
def q11EdgeS001G035082P03LogPositive : QI := ⟨((316306483805 : Rat) / 274877906944), ((1265225935225 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P03LogPositive_exact : logPos q11EdgeS001G035082P03LogArgument q11EdgeS001G035082P03LogK = q11EdgeS001G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P03LogArgument q11EdgeS001G035082P03LogK q11EdgeS001G035082P03LogDown q11EdgeS001G035082P03LogUp q11EdgeS001G035082P03LogY q11EdgeS001G035082P03LogH0 q11EdgeS001G035082P03LogP6 q11EdgeS001G035082P03LogPositive
    q11EdgeS001G035082P03LogDown_exact q11EdgeS001G035082P03LogUp_exact q11EdgeS001G035082P03LogY_exact q11EdgeS001G035082P03LogH0_exact q11EdgeS001G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03LogDown = N3.frac (868739498685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P03LogUp = N3.frac (434369749343) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082P03LogY = N3.frac (-230772129091) (1968251126461) := rfl
  have hBridge7 : q11EdgeS001G035082P03LogH0 = N3.frac (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724) (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495) := rfl
  have hBridge8 : q11EdgeS001G035082P03LogP6 = N3.frac (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681) (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (868739498685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868739498684 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968251126461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968251126460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230772129091 : Int) * 1 < (0 : Int) * 1968251126461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230772129090 rfl
  have hBridge16 : q11EdgeS001G035082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P03LogY) = N3.frac (230772129091) (1968251126461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230772129091) (1968251126461))
  have hInt18 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230772129091 : Int) * (433922643054556544757699270368566704562027780340614570880790955087203638808837885449319606056849467401187503840117190528368724 : Int) * (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) = (-100137252198494037502582695337651386693832733541492497701577459859569341297398073972601854667068530775861438922887582517180949672574949884 : Int) * 1968251126461 * 431926933088391952698871326306598145556894125260830480208013390653782662432321556676134703526033233571922486477515963821767495 := rfl
  have hBridge22 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0) = N3.frac (-100137252198494037502582695337651386693832733541492497701577459859569341297398073972601854667068530775861438922887582517180949672574949884) (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-100137252198494037502582695337651386693832733541492497701577459859569341297398073972601854667068530775861438922887582517180949672574949884 : Int) * (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) = (-200274504396988075005165390675302773387665467082984995403154919719138682594796147945203709334137061551722877845775165034361899345149899768 : Int) * 1 * 850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) = N3.frac (-200274504396988075005165390675302773387665467082984995403154919719138682594796147945203709334137061551722877845775165034361899345149899768) (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6653445635764416508745706847372791326523451455735570882058074535003138787630782452480073511151059867354635004698577469306357219652387004329666108485926659404781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230772129091 : Int) * (22813939328646751426282482230535022974662137577409781854791089930482411956761090350175904262298649681934548562353076773633824567260733681 : Int) * (6653445635764416508745706847372791326523451455735570882058074535003138787630782452480073511151059867354635004698577469306357219652387004329666108485926659404781 : Int) = (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 1968251126461 * 3380384518172534883065611550565699715348550440488806370428940274481721455443338007022532088170985034512212393261675469765601865628219914593894523121 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) = N3.frac (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971) (6653445635764416508745706847372791326523451455735570882058074535003138787630782452480073511151059867354635004698577469306357219652387004329666108485926659404781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968251126461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230772129091 : Int) * (-230772129091 : Int) * (3874012496814995414384521 : Int) = (53255775565193168486281 : Int) * 1968251126461 * 1968251126461 := rfl
  have hBridge37 : (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) = N3.frac (53255775565193168486281) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P03LogY ^ 2) = (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogY) := pow_two q11EdgeS001G035082P03LogY
  have hBridge39 : (q11EdgeS001G035082P03LogY ^ 2) = N3.frac (53255775565193168486281) (3874012496814995414384521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3874012496814995414384521 - (53255775565193168486281 : Int) * 1) * (3874012496814995414384521 : Int) = (3820756721249802245898240 : Int) * 1 * 3874012496814995414384521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2)) = N3.frac (3820756721249802245898240) (3874012496814995414384521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6653445635764416508745706847372791326523451455735570882058074535003138787630782452480073511151059867354635004698577469306357219652387004329666108485926659404781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3874012496814995414384521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6561981189584958280532114248722001671965011191564439768351646379188520982174542444747213314625823078227476775457174869918421716990300382122332848304647978352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3820756721249802245898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 3874012496814995414384521 * (6561981189584958280532114248722001671965011191564439768351646379188520982174542444747213314625823078227476775457174869918421716990300382122332848304647978352640 : Int) = (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 6653445635764416508745706847372791326523451455735570882058074535003138787630782452480073511151059867354635004698577469306357219652387004329666108485926659404781 * (3820756721249802245898240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))) = N3.frac (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971) (6561981189584958280532114248722001671965011191564439768351646379188520982174542444747213314625823078227476775457174869918421716990300382122332848304647978352640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6561981189584958280532114248722001671965011191564439768351646379188520982174542444747213314625823078227476775457174869918421716990300382122332848304647978352640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * (3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 : Int) = (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 1 * 6561981189584958280532114248722001671965011191564439768351646379188520982174542444747213314625823078227476775457174869918421716990300382122332848304647978352640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2)))) = N3.frac (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971) (3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G035082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G035082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((434369749343 : Int) * 1099511627776 - (868739498685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868739498685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (868739498685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (868739498685 : Int) = (1 : Int) * 1099511627776 * (868739498685 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) / q11EdgeS001G035082P03LogDown) = N3.frac (1) (868739498685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-200274504396988075005165390675302773387665467082984995403154919719138682594796147945203709334137061551722877845775165034361899345149899768 : Int) * 3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 - (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195) * (36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520 : Int) = (-8502223986388638154062986691531800896404853374983717398906343538761353044319663644085553895672885213938640226022585975622301020281021836568088776135478418949329 : Int) * 850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 * 3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) = N3.frac (-8502223986388638154062986691531800896404853374983717398906343538761353044319663644085553895672885213938640226022585975622301020281021836568088776135478418949329) (36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8502223986388638154062986691531800896404853374983717398906343538761353044319663644085553895672885213938640226022585975622301020281021836568088776135478418949329 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520) * (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Int) = (3960645902494589761513505109121314506503629475154434274537756129119002135173179564578168875036242949515328348151932752907444916781237797299937308209752502422784659805722975743 : Int) * 36090896542717270542926628367971009195807561553604418725934055085536865401959983446109673230442026930251122265014461784551319443446652101672830665675563880939520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogK : Rat) * L2.lo)) = N3.frac (3960645902494589761513505109121314506503629475154434274537756129119002135173179564578168875036242949515328348151932752907444916781237797299937308209752502422784659805722975743) (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-200274504396988075005165390675302773387665467082984995403154919719138682594796147945203709334137061551722877845775165034361899345149899768 : Int) * 3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 + (5264821351824709994483849359536941943905381635124012183599998822273877387990712252536708172976841108794385731444152695926058748199941245287103613971 : Int) * 850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195) * (4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280 : Int) = (-944691554030312453813649230183684023388337850246422111437068363413572563358848704616639802901897514903683302403234387725614406774516504900854452082129126604663 : Int) * 850140672600072434582640917126254902649210504209142828109785921753279774583088610103175185170489180616858756670746835741303994665784185195 * 3280990594792479140266057124361000835982505595782219884175823189594260491087271222373606657312911539113738387728587434959210858495150191061166424152323989176320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) = N3.frac (-944691554030312453813649230183684023388337850246422111437068363413572563358848704616639802901897514903683302403234387725614406774516504900854452082129126604663) (4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868739498685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-944691554030312453813649230183684023388337850246422111437068363413572563358848704616639802901897514903683302403234387725614406774516504900854452082129126604663 : Int) * 868739498685 + (1 : Int) * 4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280) * (7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904 : Int) = (-1700444797246253620822176710999044870632497996718061721864907300095749130596489115307119733139360526407493101880859774889795422399929509258766212942896674199715 : Int) * 4010099615857474504769625374219001021756395728178268747326006120615207266884442605123297025604669658916791362779384642727924382605183566852536740630618208993280 * 868739498685 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) / q11EdgeS001G035082P03LogDown)) = N3.frac (-1700444797246253620822176710999044870632497996718061721864907300095749130596489115307119733139360526407493101880859774889795422399929509258766212942896674199715) (7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1700444797246253620822176710999044870632497996718061721864907300095749130596489115307119733139360526407493101880859774889795422399929509258766212942896674199715 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904) * (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Int) = (3960645902509597739001477838768189037708636708595725206999821078287189870615253975753041174304965726766895622539213327232417656269019628454127405094278598018535436223584068097 : Int) * 7218179308543454108585325673594201839161512310720883745186811017107373080391996689221934646088405386050224453002892356910263888689330420334566133135112776187904 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) / q11EdgeS001G035082P03LogDown)) + ((q11EdgeS001G035082P03LogK : Rat) * L2.hi)) = N3.frac (3960645902509597739001477838768189037708636708595725206999821078287189870615253975753041174304965726766895622539213327232417656269019628454127405094278598018535436223584068097) (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265225935220 : Int) * 3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 ≤ (3960645902494589761513505109121314506503629475154434274537756129119002135173179564578168875036242949515328348151932752907444916781237797299937308209752502422784659805722975743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222624178671099266158635678022179021600906035151197718192557378957124958927022623606265655264059828863996404264466111985822036989308138715054131940003613712868979708493037568 rfl
  have hInt115 : (3960645902494589761513505109121314506503629475154434274537756129119002135173179564578168875036242949515328348151932752907444916781237797299937308209752502422784659805722975743 : Int) * 1099511627776 < ((1265225935220 : Int)+1) * 3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3219271930215359182530503532485310106112064846654643606225897276264515189422737760582355220136676687158792813208989487279402366720737876230246033777651938287131020291506962431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogK : Rat) * L2.lo))) = N3.frac (1265225935220) 1099511627776 := root129_rdn_cert (1265225935220 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265225935225 : Int)-1) * 3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 < (3960645902509597739001477838768189037708636708595725206999821078287189870615253975753041174304965726766895622539213327232417656269019628454127405094278598018535436223584068097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956485500551724907735068312046632513637237790081744050667532949945047154528547444736977414019311073503336840445572915961918058050666347378287143903102053731152994112500662271 rfl
  have hInt119 : (3960645902509597739001477838768189037708636708595725206999821078287189870615253975753041174304965726766895622539213327232417656269019628454127405094278598018535436223584068097 : Int) * 1099511627776 ≤ (1265225935225 : Int) * 3441896108886458448689139210507489127712970881805841324418454655221640148349760384188620875400736516022789217473455599265224403710046014945300165717655552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485410608334733540954070898460856614075733091724097273750921705276592993821212939451643461381425442519452377027882683303306345659379667567013021814553498268847005887499337728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) / q11EdgeS001G035082P03LogDown)) + ((q11EdgeS001G035082P03LogK : Rat) * L2.hi))) = N3.frac (1265225935225) 1099511627776 := root129_rup_cert (1265225935225 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P03LogPositive.lo = N3.frac (316306483805) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G035082P03LogPositive.hi = N3.frac (1265225935225) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265225935220 : Int) * 274877906944 = (316306483805 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogK : Rat) * L2.lo))) = q11EdgeS001G035082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265225935225 : Int) * 1099511627776 = (1265225935225 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P03LogY * q11EdgeS001G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P03LogY) * q11EdgeS001G035082P03LogP6) / ((1 : Rat) - (q11EdgeS001G035082P03LogY ^ 2))))) + ((q11EdgeS001G035082P03LogUp - q11EdgeS001G035082P03LogDown) / q11EdgeS001G035082P03LogDown)) + ((q11EdgeS001G035082P03LogK : Rat) * L2.hi))) = q11EdgeS001G035082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P03LogValue : QI := ⟨((316306483805 : Rat) / 274877906944), ((1265225935225 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P03LogValue_exact : logI q11EdgeS001G035082P03LogArgument = q11EdgeS001G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P03LogArgument q11EdgeS001G035082P03LogK q11EdgeS001G035082P03LogPositive q11EdgeS001G035082P03LogValue q11EdgeS001G035082P03LogK_exact q11EdgeS001G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03LogArgument = N3.frac (4971460994247426835594287286979868849861601) (1573020214482853821219868518533831626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573020214482853821219868518533831626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573020214482853821219868518533831626562499 rfl
  have hInt7 : (0 : Int) * 1573020214482853821219868518533831626562500 < (4971460994247426835594287286979868849861601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971460994247426835594287286979868849861600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P03LogPositive.lo = N3.frac (316306483805) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G035082P03LogPositive.hi = N3.frac (1265225935225) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P03LogValue.lo = N3.frac (316306483805) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G035082P03LogValue.hi = N3.frac (1265225935225) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316306483805 : Int) * 274877906944 = (316306483805 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G035082P03LogPositive.lo = q11EdgeS001G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265225935225 : Int) * 1099511627776 = (1265225935225 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P03LogPositive.hi = q11EdgeS001G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P03AtanMagnitude : Rat := ((2223493364377973329551 : Rat) / 165946536012500000000)
def q11EdgeS001G035082P03AtanReduced : Rat := ((165946536012500000000 : Rat) / 2223493364377973329551)
def q11EdgeS001G035082P03AtanRatio : Rat := ((165946536012500000000 : Rat) / 2223493364377973329551)
def q11EdgeS001G035082P03AtanDown : Rat := ((20515031533 : Rat) / 274877906944)
def q11EdgeS001G035082P03AtanUp : Rat := ((82060126133 : Rat) / 1099511627776)
def q11EdgeS001G035082P03AtanIndex : Nat := 0
theorem q11EdgeS001G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P03AtanArgument = q11EdgeS001G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P03AtanArgument = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165946536012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165946536012499999999 rfl
  have hInt5 : (0 : Int) * 165946536012500000000 ≤ (2223493364377973329551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223493364377973329551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P03AtanMagnitude = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hInt8 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223493364377973329551 : Int) * 165946536012500000000 = (2223493364377973329551 : Int) * 165946536012500000000 := rfl
  have hBridge11 : q11EdgeS001G035082P03AtanArgument = q11EdgeS001G035082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P03AtanMagnitude = q11EdgeS001G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P03AtanMagnitude = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (165946536012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165946536012499999999 rfl
  have hInt5 : (1 : Int) * 165946536012500000000 < (2223493364377973329551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057546828365473329550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (165946536012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 165946536012500000000 * (2223493364377973329551 : Int) = (165946536012500000000 : Int) * 1 * (2223493364377973329551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P03AtanMagnitude) = N3.frac (165946536012500000000) (2223493364377973329551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P03AtanReduced = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hInt14 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (165946536012500000000 : Int) * 2223493364377973329551 = (165946536012500000000 : Int) * 2223493364377973329551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P03AtanMagnitude) = q11EdgeS001G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P03AtanIndex_exact : atIdx q11EdgeS001G035082P03AtanReduced = q11EdgeS001G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P03AtanReduced = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2223493364377973329551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2223493364377973329550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (165946536012500000000 : Int) * 8 < (1 : Int) * 2223493364377973329551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895921076277973329550 rfl
  have hBridge13 : q11EdgeS001G035082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P03AtanIndex]
theorem q11EdgeS001G035082P03AtanRatio_exact : (q11EdgeS001G035082P03AtanReduced - (q11EdgeS001G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P03AtanReduced * ((q11EdgeS001G035082P03AtanIndex : Rat) / 4)) = q11EdgeS001G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P03AtanReduced = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((165946536012500000000 : Int) * 1 - (0 : Int) * 2223493364377973329551) * (2223493364377973329551 : Int) = (165946536012500000000 : Int) * 2223493364377973329551 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P03AtanReduced - ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (165946536012500000000) (2223493364377973329551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165946536012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2223493364377973329551 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P03AtanReduced * ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P03AtanReduced * ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (165946536012500000000 : Int) * 1 * (2223493364377973329551 : Int) = (165946536012500000000 : Int) * 2223493364377973329551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P03AtanReduced - ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P03AtanReduced * ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (165946536012500000000) (2223493364377973329551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P03AtanRatio = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hInt35 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2223493364377973329551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (165946536012500000000 : Int) * 2223493364377973329551 = (165946536012500000000 : Int) * 2223493364377973329551 := rfl
  have hBridge38 : ((q11EdgeS001G035082P03AtanReduced - ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P03AtanReduced * ((q11EdgeS001G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P03AtanDown_exact : rdn q11EdgeS001G035082P03AtanRatio = q11EdgeS001G035082P03AtanDown := by
  have hBridge1 : q11EdgeS001G035082P03AtanRatio = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hInt2 : 0 < (2223493364377973329551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82060126132 : Int) * 2223493364377973329551 ≤ (165946536012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370952137712937073268 rfl
  have hInt4 : (165946536012500000000 : Int) * 1099511627776 < ((82060126132 : Int)+1) * 2223493364377973329551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852541226665036256282 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P03AtanRatio) = N3.frac (82060126132) 1099511627776 := root129_rdn_cert (82060126132 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82060126132 : Int) * 274877906944 = (20515031533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P03AtanRatio) = q11EdgeS001G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P03AtanUp_exact : rup q11EdgeS001G035082P03AtanRatio = q11EdgeS001G035082P03AtanUp := by
  have hBridge1 : q11EdgeS001G035082P03AtanRatio = N3.frac (165946536012500000000) (2223493364377973329551) := rfl
  have hInt2 : 0 < (2223493364377973329551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82060126133 : Int)-1) * 2223493364377973329551 < (165946536012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370952137712937073267 rfl
  have hInt4 : (165946536012500000000 : Int) * 1099511627776 ≤ (82060126133 : Int) * 2223493364377973329551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1852541226665036256283 rfl
  have hBridge5 : (rup q11EdgeS001G035082P03AtanRatio) = N3.frac (82060126133) 1099511627776 := root129_rup_cert (82060126133 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P03AtanUp = N3.frac (82060126133) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82060126133 : Int) * 1099511627776 = (82060126133 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P03AtanRatio) = q11EdgeS001G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P03AtanH0 : Rat := ((8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G035082P03AtanH1 : Rat := ((37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G035082P03AtanH2 : Rat := ((297747669874814222350836339497570553864467347904806963761036993257969053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G035082P03AtanH3 : Rat := ((562752662734318595956806287175881896449459683119 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G035082P03AtanH4 : Rat := ((827348702315857698639695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P03AtanP1 : Rat := ((420866518799984330089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G035082P03AtanP2 : Rat := ((177128626646817563558215048591946110747921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G035082P03AtanP3 : Rat := ((74547508476668249483628600783011007274546479136542583934494969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G035082P03AtanP4 : Rat := ((31374550377787689029841565666614862557588528210197494672574271860005953634005822241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G035082P03AtanP5 : Rat := ((13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G035082P03AtanP6 : Rat := ((5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G035082P03AtanH6_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 6 0 = q11EdgeS001G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P03AtanH5_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 5 1 = q11EdgeS001G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-420866518799984330089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH6)) = q11EdgeS001G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 5 0 q11EdgeS001G035082P03AtanH6 q11EdgeS001G035082P03AtanH5 q11EdgeS001G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_169f24aa6ebd6d79 : q11EdgeS001G035082P03AtanH4 = N3.frac (827348702315857698639695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanH4_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 4 2 = q11EdgeS001G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH4 = N3.frac (827348702315857698639695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_169f24aa6ebd6d79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420866518799984330089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-420866518799984330089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH5) = N3.frac (-420866518799984330089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-420866518799984330089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827348702315857698639695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH5)) = N3.frac (827348702315857698639695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827348702315857698639695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827348702315857698639695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH5)) = q11EdgeS001G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 4 1 q11EdgeS001G035082P03AtanH5 q11EdgeS001G035082P03AtanH4 q11EdgeS001G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5909fc14a3eda6e : q11EdgeS001G035082P03AtanH3 = N3.frac (562752662734318595956806287175881896449459683119) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanH3_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 3 3 = q11EdgeS001G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH3 = N3.frac (562752662734318595956806287175881896449459683119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5909fc14a3eda6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH4 = N3.frac (827348702315857698639695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_169f24aa6ebd6d79
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-420866518799984330089 : Int) * (827348702315857698639695 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-348203368177359563182136675159739651158282855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH4) = N3.frac (-348203368177359563182136675159739651158282855) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-348203368177359563182136675159739651158282855 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562752662734318595956806287175881896449459683119 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH4)) = N3.frac (562752662734318595956806287175881896449459683119) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562752662734318595956806287175881896449459683119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562752662734318595956806287175881896449459683119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH4)) = q11EdgeS001G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 3 2 q11EdgeS001G035082P03AtanH4 q11EdgeS001G035082P03AtanH3 q11EdgeS001G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9319c55d62415255 : q11EdgeS001G035082P03AtanH2 = N3.frac (297747669874814222350836339497570553864467347904806963761036993257969053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanH2_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 2 4 = q11EdgeS001G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH2 = N3.frac (297747669874814222350836339497570553864467347904806963761036993257969053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9319c55d62415255
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH3 = N3.frac (562752662734318595956806287175881896449459683119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5909fc14a3eda6e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-420866518799984330089 : Int) * (562752662734318595956806287175881896449459683119 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-236843754110414338486304757460622208964261890464580781887967437067591 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH3) = N3.frac (-236843754110414338486304757460622208964261890464580781887967437067591) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-236843754110414338486304757460622208964261890464580781887967437067591 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297747669874814222350836339497570553864467347904806963761036993257969053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH3)) = N3.frac (297747669874814222350836339497570553864467347904806963761036993257969053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297747669874814222350836339497570553864467347904806963761036993257969053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297747669874814222350836339497570553864467347904806963761036993257969053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH3)) = q11EdgeS001G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 2 3 q11EdgeS001G035082P03AtanH3 q11EdgeS001G035082P03AtanH2 q11EdgeS001G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc1349d8a60a030f : q11EdgeS001G035082P03AtanH1 = N3.frac (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanH1_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 1 5 = q11EdgeS001G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH1 = N3.frac (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cc1349d8a60a030f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH2 = N3.frac (297747669874814222350836339497570553864467347904806963761036993257969053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9319c55d62415255
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420866518799984330089 : Int) * (297747669874814222350836339497570553864467347904806963761036993257969053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-125312025301020027878038246752871688246110767013669303714701320068906190019290636424898735717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH2) = N3.frac (-125312025301020027878038246752871688246110767013669303714701320068906190019290636424898735717) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-125312025301020027878038246752871688246110767013669303714701320068906190019290636424898735717 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH2)) = N3.frac (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH2)) = q11EdgeS001G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 1 4 q11EdgeS001G035082P03AtanH2 q11EdgeS001G035082P03AtanH1 q11EdgeS001G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_90c85638d735aaf6 : q11EdgeS001G035082P03AtanH0 = N3.frac (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanH0_exact : hsum (-q11EdgeS001G035082P03AtanDown ^ 2) 0 6 = q11EdgeS001G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge8 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (-420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P03AtanH0 = N3.frac (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_90c85638d735aaf6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P03AtanH1 = N3.frac (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cc1349d8a60a030f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420866518799984330089 : Int) * (37519112817360282846362838075052436727985025147932832608041174184000060229607171693844284772763 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-15790538399906294525773435907448274840817976589537085619416012996563590104741300263734350937643208608254152148565907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH1) = N3.frac (-15790538399906294525773435907448274840817976589537085619416012996563590104741300263734350937643208608254152148565907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-15790538399906294525773435907448274840817976589537085619416012996563590104741300263734350937643208608254152148565907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH1)) = N3.frac (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P03AtanDown ^ 2)) * q11EdgeS001G035082P03AtanH1)) = q11EdgeS001G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P03AtanDown ^ 2) 0 5 q11EdgeS001G035082P03AtanH1 q11EdgeS001G035082P03AtanH0 q11EdgeS001G035082P03AtanH1_exact hBridge33
theorem q11EdgeS001G035082P03AtanP0_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf6347ce4dd9ccd2 : q11EdgeS001G035082P03AtanP1 = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP1_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP1 = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bf6347ce4dd9ccd2
  have hBridge2 : q11EdgeS001G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP0 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420866518799984330089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (420866518799984330089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP0 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 0 q11EdgeS001G035082P03AtanP0 q11EdgeS001G035082P03AtanP1 q11EdgeS001G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3afaca4eacff0b25 : q11EdgeS001G035082P03AtanP2 = N3.frac (177128626646817563558215048591946110747921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP2_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP2 = N3.frac (177128626646817563558215048591946110747921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3afaca4eacff0b25
  have hBridge2 : q11EdgeS001G035082P03AtanP1 = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bf6347ce4dd9ccd2
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420866518799984330089 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (177128626646817563558215048591946110747921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP1 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (177128626646817563558215048591946110747921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177128626646817563558215048591946110747921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (177128626646817563558215048591946110747921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP1 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 1 q11EdgeS001G035082P03AtanP1 q11EdgeS001G035082P03AtanP2 q11EdgeS001G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_673a07805c990271 : q11EdgeS001G035082P03AtanP3 = N3.frac (74547508476668249483628600783011007274546479136542583934494969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP3_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP3 = N3.frac (74547508476668249483628600783011007274546479136542583934494969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_673a07805c990271
  have hBridge2 : q11EdgeS001G035082P03AtanP2 = N3.frac (177128626646817563558215048591946110747921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3afaca4eacff0b25
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177128626646817563558215048591946110747921 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (74547508476668249483628600783011007274546479136542583934494969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP2 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (74547508476668249483628600783011007274546479136542583934494969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74547508476668249483628600783011007274546479136542583934494969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (74547508476668249483628600783011007274546479136542583934494969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP2 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 2 q11EdgeS001G035082P03AtanP2 q11EdgeS001G035082P03AtanP3 q11EdgeS001G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25525299ac488985 : q11EdgeS001G035082P03AtanP4 = N3.frac (31374550377787689029841565666614862557588528210197494672574271860005953634005822241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP4_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP4 = N3.frac (31374550377787689029841565666614862557588528210197494672574271860005953634005822241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25525299ac488985
  have hBridge2 : q11EdgeS001G035082P03AtanP3 = N3.frac (74547508476668249483628600783011007274546479136542583934494969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_673a07805c990271
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74547508476668249483628600783011007274546479136542583934494969 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31374550377787689029841565666614862557588528210197494672574271860005953634005822241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP3 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (31374550377787689029841565666614862557588528210197494672574271860005953634005822241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31374550377787689029841565666614862557588528210197494672574271860005953634005822241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31374550377787689029841565666614862557588528210197494672574271860005953634005822241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP3 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 3 q11EdgeS001G035082P03AtanP3 q11EdgeS001G035082P03AtanP4 q11EdgeS001G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f71df0563b00fec : q11EdgeS001G035082P03AtanP5 = N3.frac (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP5_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP5 = N3.frac (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f71df0563b00fec
  have hBridge2 : q11EdgeS001G035082P03AtanP4 = N3.frac (31374550377787689029841565666614862557588528210197494672574271860005953634005822241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_25525299ac488985
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31374550377787689029841565666614862557588528210197494672574271860005953634005822241 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP4 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP4 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 4 q11EdgeS001G035082P03AtanP4 q11EdgeS001G035082P03AtanP5 q11EdgeS001G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7bda70ea59693407 : q11EdgeS001G035082P03AtanP6 = N3.frac (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanP6_exact : (q11EdgeS001G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P03AtanP6 = N3.frac (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7bda70ea59693407
  have hBridge2 : q11EdgeS001G035082P03AtanP5 = N3.frac (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f71df0563b00fec
  have hBridge3 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20515031533 : Int) * (20515031533 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (420866518799984330089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P03AtanDown ^ 2) = (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanDown) := pow_two q11EdgeS001G035082P03AtanDown
  have hBridge10 : (q11EdgeS001G035082P03AtanDown ^ 2) = N3.frac (420866518799984330089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13204497796414237891074284108185805291274651880073859598716204848131564440237303607748369632992001709449 : Int) * (420866518799984330089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P03AtanP5 * (q11EdgeS001G035082P03AtanDown ^ 2)) = N3.frac (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P03AtanP5 * (q11EdgeS001G035082P03AtanDown ^ 2)) = q11EdgeS001G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P03AtanDown ^ 2) 5 q11EdgeS001G035082P03AtanP5 q11EdgeS001G035082P03AtanP6 q11EdgeS001G035082P03AtanP5_exact hBridge19
def q11EdgeS001G035082P03AtanSeries : QI := ⟨((171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Rat) / (45045 * 2 ^ 494)), ((171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G035082P03AtanShifted : QI := ⟨((171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Rat) / (45045 * 2 ^ 494)), ((171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G035082P03AtanPositive : QI := ⟨((65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G035082P03AtanValue : QI := ⟨((1645200554497 : Rat) / 1099511627776), ((1645200554499 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6906b6ac5b477183 : q11EdgeS001G035082P03AtanSeries.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea7134bbf39f384b : q11EdgeS001G035082P03AtanSeries.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanSeries_exact : atser q11EdgeS001G035082P03AtanRatio = q11EdgeS001G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P03AtanRatio q11EdgeS001G035082P03AtanDown q11EdgeS001G035082P03AtanUp q11EdgeS001G035082P03AtanH0 q11EdgeS001G035082P03AtanP6 q11EdgeS001G035082P03AtanSeries
    q11EdgeS001G035082P03AtanDown_exact q11EdgeS001G035082P03AtanUp_exact q11EdgeS001G035082P03AtanH0_exact q11EdgeS001G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03AtanDown = N3.frac (20515031533) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G035082P03AtanUp = N3.frac (82060126133) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P03AtanH0 = N3.frac (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_90c85638d735aaf6
  have hBridge7 : q11EdgeS001G035082P03AtanP6 = N3.frac (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7bda70ea59693407
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20515031533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20515031533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20515031533 : Int) * (8517206428506773109883406185779903089821763059170636208408136277360400531035123372770667684885871334853931222002253933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (174730758453886760453334551854721968085377600508540146643164475463809850899695501122935561132897757940709200968389462832568269289 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) = N3.frac (174730758453886760453334551854721968085377600508540146643164475463809850899695501122935561132897757940709200968389462832568269289) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20515031533 : Int) * (5557331020078924510666218037587436494787018765508182773320137343527475831716316625160667750446563991836905608810701086310961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) = N3.frac (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat)) = N3.frac (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((174730758453886760453334551854721968085377600508540146643164475463809850899695501122935561132897757940709200968389462832568269289 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) - ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat))) = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((174730758453886760453334551854721968085377600508540146643164475463809850899695501122935561132897757940709200968389462832568269289 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (114008821116238192485044057878959638935190680093463102364190008706357020139555637075783240091747435124036473157896095413506719558533213 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171629676867797958616928390184167651367040273194926038469944860117980266094748538488971711793533099710292409341478573139881848691896874889750256345868997 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) + ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat))) = N3.frac (171629676867797958616928390184167651367040273194926038469944860117980266094748538488971711793533099710292409341478573139881848691896874889750256345868997) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82060126133 : Int) * 274877906944 - (20515031533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G035082P03AtanUp - q11EdgeS001G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((171629676867797958616928390184167651367040273194926038469944860117980266094748538488971711793533099710292409341478573139881848691896874889750256345868997 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) + ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P03AtanUp - q11EdgeS001G035082P03AtanDown)) = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P03AtanSeries.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6906b6ac5b477183
  have hBridge52 : q11EdgeS001G035082P03AtanSeries.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea7134bbf39f384b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) - ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat))) = q11EdgeS001G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanH0) + ((q11EdgeS001G035082P03AtanDown * q11EdgeS001G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P03AtanUp - q11EdgeS001G035082P03AtanDown)) = q11EdgeS001G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d445d5368ac27f7 : q11EdgeS001G035082P03AtanShifted.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c06687a2ec5d010e : q11EdgeS001G035082P03AtanShifted.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanShifted_exact : atanS q11EdgeS001G035082P03AtanReduced = q11EdgeS001G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P03AtanReduced q11EdgeS001G035082P03AtanRatio q11EdgeS001G035082P03AtanIndex q11EdgeS001G035082P03AtanSeries q11EdgeS001G035082P03AtanShifted
    q11EdgeS001G035082P03AtanIndex_exact q11EdgeS001G035082P03AtanRatio_exact q11EdgeS001G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03AtanSeries.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6906b6ac5b477183
  have hBridge5 : q11EdgeS001G035082P03AtanSeries.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea7134bbf39f384b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P03AtanSeries.lo) = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P03AtanSeries.hi) = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P03AtanShifted.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d445d5368ac27f7
  have hBridge17 : q11EdgeS001G035082P03AtanShifted.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c06687a2ec5d010e
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P03AtanSeries.lo) = q11EdgeS001G035082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P03AtanSeries.hi) = q11EdgeS001G035082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b924a68ab24917e6 : q11EdgeS001G035082P03AtanPositive.lo = N3.frac (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_823397e8fd5a5f7f : q11EdgeS001G035082P03AtanPositive.hi = N3.frac (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P03AtanPositive_exact : atanP q11EdgeS001G035082P03AtanMagnitude = q11EdgeS001G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P03AtanMagnitude q11EdgeS001G035082P03AtanReduced q11EdgeS001G035082P03AtanShifted q11EdgeS001G035082P03AtanPositive
    q11EdgeS001G035082P03AtanReduced_exact q11EdgeS001G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03AtanMagnitude = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165946536012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165946536012499999999 rfl
  have hInt7 : (1 : Int) * 165946536012500000000 < (2223493364377973329551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057546828365473329550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P03AtanShifted.lo = N3.frac (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d445d5368ac27f7
  have hBridge24 : q11EdgeS001G035082P03AtanShifted.hi = N3.frac (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c06687a2ec5d010e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (171629676869893347438425709376794485986324443706923464075843115607604568560162419879888064398731709366574104049362384198170121330937903122093356965358277 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P03AtanShifted.hi) = N3.frac (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (171629676867797168535798054653493730011719172004628217598531812418680882257988203434822144672968164532438573531753163567122864471955659288183715710702907 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P03AtanShifted.lo) = N3.frac (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P03AtanPositive.lo = N3.frac (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b924a68ab24917e6
  have hBridge46 : q11EdgeS001G035082P03AtanPositive.hi = N3.frac (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_823397e8fd5a5f7f
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P03AtanShifted.hi) = q11EdgeS001G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P03AtanShifted.lo) = q11EdgeS001G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P03AtanValue_exact : atanI q11EdgeS001G035082P03AtanArgument = q11EdgeS001G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P03AtanArgument q11EdgeS001G035082P03AtanMagnitude q11EdgeS001G035082P03AtanPositive q11EdgeS001G035082P03AtanValue
    q11EdgeS001G035082P03AtanMagnitude_exact q11EdgeS001G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03AtanArgument = N3.frac (2223493364377973329551) (165946536012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (165946536012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165946536012499999999 rfl
  have hInt7 : (0 : Int) * 165946536012500000000 ≤ (2223493364377973329551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223493364377973329551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P03AtanPositive.lo = N3.frac (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b924a68ab24917e6
  have hBridge10 : q11EdgeS001G035082P03AtanPositive.hi = N3.frac (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_823397e8fd5a5f7f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645200554497 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7432482034694888178388720283307173155940551606848226679430218401695155044923130013768255524626958224837907700829711777018110001575550444018556415131384978296052645888 rfl
  have hInt13 : (65752694149295030553242695593398552377870548886679459773905236681651913867591804758838779734218133722366698265319865451878131744091896758752185962797170792053594946063 : Int) * 1099511627776 < ((1645200554497 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36511006543112571216168794471703194419823699435759156286335633237781366822306976973206490854277727975441593584283963638083594393572431059613268890468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P03AtanPositive.lo) = N3.frac (1645200554497) 1099511627776 := root129_rdn_cert (1645200554497 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645200554499 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7449051478503225648333190004975535607968043493027598121674976401814386932700604167903374333708404089581795024255198546003817478423226165722569469226226466087675887615 rfl
  have hInt17 : (65752694149335011993102985674289999723797447019961790940651232146248413427039130271863011703558013979021991509345302057147245789118048094695905110510203370775367353841 : Int) * 1099511627776 ≤ (1645200554499 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36494437099304233746224324750034831967796207549579784844090875237662134934529502819071372045196282110697706260858476869097886916724755337909255836373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G035082P03AtanPositive.hi) = N3.frac (1645200554499) 1099511627776 := root129_rup_cert (1645200554499 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P03AtanValue.lo = N3.frac (1645200554497) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P03AtanValue.hi = N3.frac (1645200554499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645200554497 : Int) * 1099511627776 = (1645200554497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P03AtanPositive.lo) = q11EdgeS001G035082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645200554499 : Int) * 1099511627776 = (1645200554499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P03AtanPositive.hi) = q11EdgeS001G035082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P03 : EV := ⟨⟨((-610054308345 : Rat) / 1099511627776), ((-610054308339 : Rat) / 1099511627776)⟩, ⟨((316306483805 : Rat) / 549755813888), ((1265225935225 : Rat) / 2199023255552)⟩, ⟨((1645200554497 : Rat) / 1099511627776), ((1645200554499 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P03AtU_exact : edge q11EdgeS001G035082P03U q11EdgeS001G035082Y = q11EdgeS001G035082P03 := by
  refine q11Edge082_exact q11EdgeS001G035082P03U q11EdgeS001G035082Y q11EdgeS001G035082P03LogArgument q11EdgeS001G035082P03AtanArgument q11EdgeS001G035082P03LogValue q11EdgeS001G035082P03AtanValue q11EdgeS001G035082P03
    q11EdgeS001G035082P03LogArgument_exact q11EdgeS001G035082P03AtanArgument_exact q11EdgeS001G035082P03LogValue_exact q11EdgeS001G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P03U = N3.frac (2223493364377973329551) (1254201026344203651250) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (1254201026344203651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254201026344203651249 rfl
  have hInt18 : (0 : Int) * 1254201026344203651250 ≤ (2223493364377973329551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223493364377973329551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P03LogValue.lo = N3.frac (316306483805) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G035082P03LogValue.hi = N3.frac (1265225935225) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316306483805 : Int) * (549755813888 : Int) = (316306483805 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) = N3.frac (316306483805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265225935225 : Int) * (2199023255552 : Int) = (1265225935225 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) = N3.frac (1265225935225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P03AtanValue.lo = N3.frac (1645200554497) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P03AtanValue.hi = N3.frac (1645200554499) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316306483805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233449330083 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233449330083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2223493364377973329551 : Int) * (-233449330083 : Int) * (689504306017022607524165058560000 : Int) = (-519073036358033689784921937182733 : Int) * 1254201026344203651250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (-519073036358033689784921937182733) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1645200554497 : Int) * (8618803825212782594052063232 : Int) = (1706345831653883620770078125 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.lo) = N3.frac (1706345831653883620770078125) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-519073036358033689784921937182733 : Int) * 8618803825212782594052063232 + (1706345831653883620770078125 : Int) * 689504306017022607524165058560000) * (689504306017022607524165058560000 : Int) = (-382565369825723000123315687182733 : Int) * 689504306017022607524165058560000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.lo)) = N3.frac (-382565369825723000123315687182733) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265225935225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933797320327 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-933797320327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254201026344203651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2223493364377973329551 : Int) * (-933797320327 : Int) * (2758017224068090430096660234240000 : Int) = (-2076292145421017292317797882083177 : Int) * 1254201026344203651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2076292145421017292317797882083177) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1645200554499 : Int) * (8618803825212782594052063232 : Int) = (1706345831655957952470234375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.hi) = N3.frac (1706345831655957952470234375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2076292145421017292317797882083177 : Int) * 8618803825212782594052063232 + (1706345831655957952470234375 : Int) * 2758017224068090430096660234240000) * (2758017224068090430096660234240000 : Int) = (-1530261479291110747527322882083177 : Int) * 2758017224068090430096660234240000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.hi)) = N3.frac (-1530261479291110747527322882083177) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689504306017022607524165058560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-610054308345 : Int) * 689504306017022607524165058560000 ≤ (-382565369825723000123315687182733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305819327713827728834441292808192 rfl
  have hInt80 : (-382565369825723000123315687182733 : Int) * 1099511627776 < ((-610054308345 : Int)+1) * 689504306017022607524165058560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383684978303194878689723765751807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.lo))) = N3.frac (-610054308345) 1099511627776 := root129_rdn_cert (-610054308345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758017224068090430096660234240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-610054308339 : Int)-1) * 2758017224068090430096660234240000 < (-1530261479291110747527322882083177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386815816336229428459936466075647 rfl
  have hInt84 : (-1530261479291110747527322882083177 : Int) * 1099511627776 ≤ (-610054308339 : Int) * 2758017224068090430096660234240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2371201407731861001636723768164352 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.hi))) = N3.frac (-610054308339) 1099511627776 := root129_rup_cert (-610054308339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P03.g.lo = N3.frac (-610054308345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-610054308345 : Int) * 1099511627776 = (-610054308345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.lo))) = q11EdgeS001G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P03.g.hi = N3.frac (-610054308339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-610054308339 : Int) * 1099511627776 = (-610054308339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P03AtanValue.hi))) = q11EdgeS001G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P03.l.lo = N3.frac (316306483805) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316306483805 : Int) * 549755813888 = (316306483805 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.lo) = q11EdgeS001G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P03.l.hi = N3.frac (1265225935225) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265225935225 : Int) * 2199023255552 = (1265225935225 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P03LogValue.hi) = q11EdgeS001G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P03.a.lo = N3.frac (1645200554497) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645200554497 : Int) * 1099511627776 = (1645200554497 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P03AtanValue.lo = q11EdgeS001G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P03.a.hi = N3.frac (1645200554499) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645200554499 : Int) * 1099511627776 = (1645200554499 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P03AtanValue.hi = q11EdgeS001G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P03_exact : edge (q11EdgeS001G035082X - pinnedEdge 3) q11EdgeS001G035082Y = q11EdgeS001G035082P03 := by
  rw [q11EdgeS001G035082P03U_exact]
  exact q11EdgeS001G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
