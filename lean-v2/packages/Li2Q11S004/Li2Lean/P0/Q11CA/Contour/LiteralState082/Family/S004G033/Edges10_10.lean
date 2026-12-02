/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G033.Coordinates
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
def q11EdgeS004G033082F01U : Rat := ((1352283104734312844581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082F01LogArgument : Rat := ((1988362872719022115613500122564639861065561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082F01AtanArgument : Rat := ((1352283104734312844581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082F01U_exact : q11EdgeS004G033082X + frequencyEdge 1 = q11EdgeS004G033082F01U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 2 + (3 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (1352283104734312844581 : Int) * 409946365931480845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G033082X + frequencyEdge 1) = N3.frac (1352283104734312844581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082F01U = N3.frac (1352283104734312844581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1352283104734312844581 : Int) * 409946365931480845000 = (1352283104734312844581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X + frequencyEdge 1) = q11EdgeS004G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082F01LogArgument_exact : q11EdgeS004G033082F01U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082F01LogArgument := by
  have hBridge1 : q11EdgeS004G033082F01U = N3.frac (1352283104734312844581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1352283104734312844581 : Int) * (1352283104734312844581 : Int) * (168056022940427598817413414601914025000000 : Int) = (1828669595349872522093343872564639861065561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082F01U * q11EdgeS004G033082F01U) = N3.frac (1828669595349872522093343872564639861065561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01U ^ 2) = (q11EdgeS004G033082F01U * q11EdgeS004G033082F01U) := pow_two q11EdgeS004G033082F01U
  have hBridge8 : (q11EdgeS004G033082F01U ^ 2) = N3.frac (1828669595349872522093343872564639861065561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1828669595349872522093343872564639861065561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082F01U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082F01LogArgument = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 = (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082F01U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082F01AtanArgument_exact : q11EdgeS004G033082F01U / q11EdgeS004G033082Y = q11EdgeS004G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G033082F01U = N3.frac (1352283104734312844581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1352283104734312844581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (1352283104734312844581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082F01U / q11EdgeS004G033082Y) = N3.frac (1352283104734312844581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082F01AtanArgument = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352283104734312844581 : Int) * 399616412787500000000 = (1352283104734312844581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082F01U / q11EdgeS004G033082Y) = q11EdgeS004G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082F01LogK : Int := 4
def q11EdgeS004G033082F01LogDown : Rat := ((813057775519 : Rat) / 1099511627776)
def q11EdgeS004G033082F01LogUp : Rat := ((25408055485 : Rat) / 34359738368)
def q11EdgeS004G033082F01LogY : Rat := ((-286453852257 : Rat) / 1912569403295)
theorem q11EdgeS004G033082F01LogK_exact : logRed q11EdgeS004G033082F01LogArgument = q11EdgeS004G033082F01LogK := by
  have hBridge1 : q11EdgeS004G033082F01LogArgument = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (83418479694163283090893818352113127792041 : Int) * 1988362872719022115613500122564639861065561 + (-986969732000239442678623804027496894103659 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082F01LogArgument.num = (1988362872719022115613500122564639861065561 : Int) ∧ q11EdgeS004G033082F01LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (83418479694163283090893818352113127792041) (-986969732000239442678623804027496894103659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1988362872719022115613500122564639861065561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1988362872719022115613500122564639861065561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1988362872719022115613500122564639861065561 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2688896367046841581078614633630624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1988362872719022115613500122564639861065561 : Int) * 1 * (2688896367046841581078614633630624400000000 : Int) = (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082F01LogArgument / pow2z (4 : Int)) = N3.frac (1988362872719022115613500122564639861065561) (2688896367046841581078614633630624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2688896367046841581078614633630624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2688896367046841581078614633630624399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1988362872719022115613500122564639861065561 : Int) * 3 ≤ (4 : Int) * 2688896367046841581078614633630624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4790496850030299977473958166828578016803317 rfl
  have hBridge42 : (q11EdgeS004G033082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2688896367046841581078614633630624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2688896367046841581078614633630624399999999 rfl
  have hInt45 : (2 : Int) * 2688896367046841581078614633630624400000000 ≤ (1988362872719022115613500122564639861065561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587295884063383184683271100432670783196683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1988362872719022115613500122564639861065561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G033082F01LogDown_exact : rdn (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK) = q11EdgeS004G033082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogArgument = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2688896367046841581078614633630624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1988362872719022115613500122564639861065561 : Int) * 1 * (2688896367046841581078614633630624400000000 : Int) = (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK) = N3.frac (1988362872719022115613500122564639861065561) (2688896367046841581078614633630624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2688896367046841581078614633630624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813057775519 : Int) * 2688896367046841581078614633630624400000000 ≤ (1988362872719022115613500122564639861065561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429958230571489959866040040405397364622336 rfl
  have hInt18 : (1988362872719022115613500122564639861065561 : Int) * 1099511627776 < ((813057775519 : Int)+1) * 2688896367046841581078614633630624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258938136475351621212574593225227035377663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK)) = N3.frac (813057775519) 1099511627776 := root129_rdn_cert (813057775519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F01LogDown = N3.frac (813057775519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813057775519 : Int) * 1099511627776 = (813057775519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK)) = q11EdgeS004G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F01LogUp_exact : rup (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK) = q11EdgeS004G033082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogArgument = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2688896367046841581078614633630624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1988362872719022115613500122564639861065561 : Int) * 1 * (2688896367046841581078614633630624400000000 : Int) = (1988362872719022115613500122564639861065561 : Int) * 168056022940427598817413414601914025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK) = N3.frac (1988362872719022115613500122564639861065561) (2688896367046841581078614633630624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2688896367046841581078614633630624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813057775520 : Int)-1) * 2688896367046841581078614633630624400000000 < (1988362872719022115613500122564639861065561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429958230571489959866040040405397364622335 rfl
  have hInt18 : (1988362872719022115613500122564639861065561 : Int) * 1099511627776 ≤ (813057775520 : Int) * 2688896367046841581078614633630624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2258938136475351621212574593225227035377664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK)) = N3.frac (813057775520) 1099511627776 := root129_rup_cert (813057775520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F01LogUp = N3.frac (25408055485) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813057775520 : Int) * 34359738368 = (25408055485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082F01LogArgument / pow2z q11EdgeS004G033082F01LogK)) = q11EdgeS004G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F01LogY_exact : logCoordinate q11EdgeS004G033082F01LogDown = q11EdgeS004G033082F01LogY := by
  have hBridge1 : q11EdgeS004G033082F01LogDown = N3.frac (813057775519) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((813057775519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-286453852257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082F01LogDown - (1 : Rat)) = N3.frac (-286453852257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((813057775519 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1912569403295 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082F01LogDown + (1 : Rat)) = N3.frac (1912569403295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-286453852257 : Int) * 1099511627776 * (1912569403295 : Int) = (-286453852257 : Int) * 1099511627776 * (1912569403295 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082F01LogDown - (1 : Rat)) / (q11EdgeS004G033082F01LogDown + (1 : Rat))) = N3.frac (-286453852257) (1912569403295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082F01LogDown = ((q11EdgeS004G033082F01LogDown - (1 : Rat)) / (q11EdgeS004G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082F01LogDown = N3.frac (-286453852257) (1912569403295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt23 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-286453852257 : Int) * 1912569403295 = (-286453852257 : Int) * 1912569403295 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082F01LogDown = q11EdgeS004G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082F01LogH0 : Rat := ((50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068 : Rat) / 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125)
def q11EdgeS004G033082F01LogH1 : Rat := ((13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221 : Rat) / 41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375)
def q11EdgeS004G033082F01LogH2 : Rat := ((766036043549134473800321799390078168193648987286579089155218714124179462368 : Rat) / 3768720654992304042034573935024836311726022566768743094637300444625205578125)
def q11EdgeS004G033082F01LogH3 : Rat := ((149799418586406695072111017686294718439552979591607 : Rat) / 1030290132206220022314711103443347431229294472498125)
def q11EdgeS004G033082F01LogH4 : Rat := ((40975641231877992581373716 : Rat) / 362134250519599043328845475)
def q11EdgeS004G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F01LogP1 : Rat := ((82055809472875183994049 : Rat) / 3657921722420192356857025)
def q11EdgeS004G033082F01LogP2 : Rat := ((6733155868248792780922023398687695560067414401 : Rat) / 13380391327353506783307936408355161444536291850625)
def q11EdgeS004G033082F01LogP3 : Rat := ((552494555076194424970675029380673335994522218469576569999163600899649 : Rat) / 48944424090809143403046414740582289762675617750243416813471434345781890625)
def q11EdgeS004G033082F01LogP4 : Rat := ((45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801 : Rat) / 179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625)
def q11EdgeS004G033082F01LogP5 : Rat := ((3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249 : Rat) / 654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625)
def q11EdgeS004G033082F01LogP6 : Rat := ((305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201 : Rat) / 2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625)
theorem q11EdgeS004G033082F01LogH6_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 6 0 = q11EdgeS004G033082F01LogH6 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082F01LogH5_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 5 1 = q11EdgeS004G033082F01LogH5 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3657921722420192356857025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH6)) = q11EdgeS004G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 5 0 q11EdgeS004G033082F01LogH6 q11EdgeS004G033082F01LogH5 q11EdgeS004G033082F01LogH6_exact hBridge32
theorem q11EdgeS004G033082F01LogH4_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 4 2 = q11EdgeS004G033082F01LogH4 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH4 = N3.frac (40975641231877992581373716) (362134250519599043328845475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40237138946622115925427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (1 : Int) * (40237138946622115925427275 : Int) = (82055809472875183994049 : Int) * 3657921722420192356857025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH5) = N3.frac (82055809472875183994049) (40237138946622115925427275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40237138946622115925427275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362134250519599043328845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40237138946622115925427275 + (82055809472875183994049 : Int) * 9) * (362134250519599043328845475 : Int) = (40975641231877992581373716 : Int) * 9 * 40237138946622115925427275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH5)) = N3.frac (40975641231877992581373716) (362134250519599043328845475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362134250519599043328845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362134250519599043328845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40975641231877992581373716 : Int) * 362134250519599043328845475 = (40975641231877992581373716 : Int) * 362134250519599043328845475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH5)) = q11EdgeS004G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 4 1 q11EdgeS004G033082F01LogH5 q11EdgeS004G033082F01LogH4 q11EdgeS004G033082F01LogH5_exact hBridge32
theorem q11EdgeS004G033082F01LogH3_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 3 3 = q11EdgeS004G033082F01LogH3 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH3 = N3.frac (149799418586406695072111017686294718439552979591607) (1030290132206220022314711103443347431229294472498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH4 = N3.frac (40975641231877992581373716) (362134250519599043328845475) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362134250519599043328845475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147184304600888574616387300491906775889899210356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (40975641231877992581373716 : Int) * (147184304600888574616387300491906775889899210356875 : Int) = (373587712216874350817673884912563221379109890676 : Int) * 3657921722420192356857025 * 362134250519599043328845475 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH4) = N3.frac (373587712216874350817673884912563221379109890676) (147184304600888574616387300491906775889899210356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147184304600888574616387300491906775889899210356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1030290132206220022314711103443347431229294472498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147184304600888574616387300491906775889899210356875 + (373587712216874350817673884912563221379109890676 : Int) * 7) * (1030290132206220022314711103443347431229294472498125 : Int) = (149799418586406695072111017686294718439552979591607 : Int) * 7 * 147184304600888574616387300491906775889899210356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH4)) = N3.frac (149799418586406695072111017686294718439552979591607) (1030290132206220022314711103443347431229294472498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1030290132206220022314711103443347431229294472498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1030290132206220022314711103443347431229294472498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149799418586406695072111017686294718439552979591607 : Int) * 1030290132206220022314711103443347431229294472498125 = (149799418586406695072111017686294718439552979591607 : Int) * 1030290132206220022314711103443347431229294472498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH4)) = q11EdgeS004G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 3 2 q11EdgeS004G033082F01LogH4 q11EdgeS004G033082F01LogH3 q11EdgeS004G033082F01LogH4_exact hBridge32
theorem q11EdgeS004G033082F01LogH2_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 2 4 = q11EdgeS004G033082F01LogH2 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH2 = N3.frac (766036043549134473800321799390078168193648987286579089155218714124179462368) (3768720654992304042034573935024836311726022566768743094637300444625205578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH3 = N3.frac (149799418586406695072111017686294718439552979591607) (1030290132206220022314711103443347431229294472498125) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1030290132206220022314711103443347431229294472498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (149799418586406695072111017686294718439552979591607 : Int) * (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) = (12291912550673665393407012385110905848444473932830470227758625199138346743 : Int) * 3657921722420192356857025 * 1030290132206220022314711103443347431229294472498125 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH3) = N3.frac (12291912550673665393407012385110905848444473932830470227758625199138346743) (3768720654992304042034573935024836311726022566768743094637300444625205578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3768720654992304042034573935024836311726022566768743094637300444625205578125 + (12291912550673665393407012385110905848444473932830470227758625199138346743 : Int) * 5) * (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) = (766036043549134473800321799390078168193648987286579089155218714124179462368 : Int) * 5 * 3768720654992304042034573935024836311726022566768743094637300444625205578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH3)) = N3.frac (766036043549134473800321799390078168193648987286579089155218714124179462368) (3768720654992304042034573935024836311726022566768743094637300444625205578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766036043549134473800321799390078168193648987286579089155218714124179462368 : Int) * 3768720654992304042034573935024836311726022566768743094637300444625205578125 = (766036043549134473800321799390078168193648987286579089155218714124179462368 : Int) * 3768720654992304042034573935024836311726022566768743094637300444625205578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH3)) = q11EdgeS004G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 2 3 q11EdgeS004G033082F01LogH3 q11EdgeS004G033082F01LogH2 q11EdgeS004G033082F01LogH3_exact hBridge32
theorem q11EdgeS004G033082F01LogH1_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 1 5 = q11EdgeS004G033082F01LogH1 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH1 = N3.frac (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221) (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH2 = N3.frac (766036043549134473800321799390078168193648987286579089155218714124179462368) (3768720654992304042034573935024836311726022566768743094637300444625205578125) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3768720654992304042034573935024836311726022566768743094637300444625205578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (766036043549134473800321799390078168193648987286579089155218714124179462368 : Int) * (13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125 : Int) = (62857707638822895536845006553198021556576522844615319318748940550883294087943351260536083731448032 : Int) * 3657921722420192356857025 * 3768720654992304042034573935024836311726022566768743094637300444625205578125 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH2) = N3.frac (62857707638822895536845006553198021556576522844615319318748940550883294087943351260536083731448032) (13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125 + (62857707638822895536845006553198021556576522844615319318748940550883294087943351260536083731448032 : Int) * 3) * (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 : Int) = (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221 : Int) * 3 * 13785685149630004312543636288577975380995938874648748905408002966214157922927450613661602623092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH2)) = N3.frac (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221) (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221 : Int) * 41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 = (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221 : Int) * 41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH2)) = q11EdgeS004G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 1 4 q11EdgeS004G033082F01LogH2 q11EdgeS004G033082F01LogH1 q11EdgeS004G033082F01LogH2_exact hBridge32
theorem q11EdgeS004G033082F01LogH0_exact : hsum (q11EdgeS004G033082F01LogY ^ 2) 0 6 = q11EdgeS004G033082F01LogH0 := by
  have hBridge1 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt2 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge6 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge8 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F01LogH0 = N3.frac (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068) (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F01LogH1 = N3.frac (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221) (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375) := rfl
  have hInt19 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82055809472875183994049 : Int) * (13974258272546472999154171308237569445665668443182594863364249787866807805191280667443210874286922221 : Int) * (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) = (382223024778941094617675533156052888663390953835909182671468225575644718043360664265993419137122847147168818378727396620943 : Int) * 3657921722420192356857025 * 41357055448890012937630908865733926142987816623946246716224008898642473768782351840984807869277734375 := rfl
  have hBridge23 : ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH1) = N3.frac (382223024778941094617675533156052888663390953835909182671468225575644718043360664265993419137122847147168818378727396620943) (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 + (382223024778941094617675533156052888663390953835909182671468225575644718043360664265993419137122847147168818378727396620943 : Int) * 1) * (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) = (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068 : Int) * 1 * 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH1)) = N3.frac (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068) (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068 : Int) * 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 = (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068 : Int) * 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F01LogY ^ 2) * q11EdgeS004G033082F01LogH1)) = q11EdgeS004G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 0 5 q11EdgeS004G033082F01LogH1 q11EdgeS004G033082F01LogH0 q11EdgeS004G033082F01LogH1_exact hBridge32
theorem q11EdgeS004G033082F01LogP0_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F01LogP0 := by
  have hBridge1 : q11EdgeS004G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082F01LogP1_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F01LogP1 := by
  have hBridge1 : q11EdgeS004G033082F01LogP1 = N3.frac (82055809472875183994049) (3657921722420192356857025) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82055809472875183994049 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP0 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82055809472875183994049 : Int) * 3657921722420192356857025 = (82055809472875183994049 : Int) * 3657921722420192356857025 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP0 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 0 q11EdgeS004G033082F01LogP0 q11EdgeS004G033082F01LogP1 q11EdgeS004G033082F01LogP0_exact hBridge19
theorem q11EdgeS004G033082F01LogP2_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F01LogP2 := by
  have hBridge1 : q11EdgeS004G033082F01LogP2 = N3.frac (6733155868248792780922023398687695560067414401) (13380391327353506783307936408355161444536291850625) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP1 = N3.frac (82055809472875183994049) (3657921722420192356857025) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13380391327353506783307936408355161444536291850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82055809472875183994049 : Int) * (82055809472875183994049 : Int) * (13380391327353506783307936408355161444536291850625 : Int) = (6733155868248792780922023398687695560067414401 : Int) * 3657921722420192356857025 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP1 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (6733155868248792780922023398687695560067414401) (13380391327353506783307936408355161444536291850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13380391327353506783307936408355161444536291850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13380391327353506783307936408355161444536291850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6733155868248792780922023398687695560067414401 : Int) * 13380391327353506783307936408355161444536291850625 = (6733155868248792780922023398687695560067414401 : Int) * 13380391327353506783307936408355161444536291850625 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP1 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 1 q11EdgeS004G033082F01LogP1 q11EdgeS004G033082F01LogP2 q11EdgeS004G033082F01LogP1_exact hBridge19
theorem q11EdgeS004G033082F01LogP3_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F01LogP3 := by
  have hBridge1 : q11EdgeS004G033082F01LogP3 = N3.frac (552494555076194424970675029380673335994522218469576569999163600899649) (48944424090809143403046414740582289762675617750243416813471434345781890625) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP2 = N3.frac (6733155868248792780922023398687695560067414401) (13380391327353506783307936408355161444536291850625) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (13380391327353506783307936408355161444536291850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48944424090809143403046414740582289762675617750243416813471434345781890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6733155868248792780922023398687695560067414401 : Int) * (82055809472875183994049 : Int) * (48944424090809143403046414740582289762675617750243416813471434345781890625 : Int) = (552494555076194424970675029380673335994522218469576569999163600899649 : Int) * 13380391327353506783307936408355161444536291850625 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP2 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (552494555076194424970675029380673335994522218469576569999163600899649) (48944424090809143403046414740582289762675617750243416813471434345781890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48944424090809143403046414740582289762675617750243416813471434345781890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48944424090809143403046414740582289762675617750243416813471434345781890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (552494555076194424970675029380673335994522218469576569999163600899649 : Int) * 48944424090809143403046414740582289762675617750243416813471434345781890625 = (552494555076194424970675029380673335994522218469576569999163600899649 : Int) * 48944424090809143403046414740582289762675617750243416813471434345781890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP2 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 2 q11EdgeS004G033082F01LogP2 q11EdgeS004G033082F01LogP3 q11EdgeS004G033082F01LogP2_exact hBridge19
theorem q11EdgeS004G033082F01LogP4_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F01LogP4 := by
  have hBridge1 : q11EdgeS004G033082F01LogP4 = N3.frac (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801) (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP3 = N3.frac (552494555076194424970675029380673335994522218469576569999163600899649) (48944424090809143403046414740582289762675617750243416813471434345781890625) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (48944424090809143403046414740582289762675617750243416813471434345781890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (552494555076194424970675029380673335994522218469576569999163600899649 : Int) * (82055809472875183994049 : Int) * (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 : Int) = (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801 : Int) * 48944424090809143403046414740582289762675617750243416813471434345781890625 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP3 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801) (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801 : Int) * 179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 = (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801 : Int) * 179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP3 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 3 q11EdgeS004G033082F01LogP3 q11EdgeS004G033082F01LogP4 q11EdgeS004G033082F01LogP3_exact hBridge19
theorem q11EdgeS004G033082F01LogP5_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F01LogP5 := by
  have hBridge1 : q11EdgeS004G033082F01LogP5 = N3.frac (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249) (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP4 = N3.frac (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801) (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45335387946133154569624218442453635649350162907454977367112315813504743964500063821462188801 : Int) * (82055809472875183994049 : Int) * (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 : Int) = (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249 : Int) * 179034872073116939123943328423090589363583621748685050719584454106677375622434423554046787312890625 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP4 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249) (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249 : Int) * 654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 = (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249 : Int) * 654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP4 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 4 q11EdgeS004G033082F01LogP4 q11EdgeS004G033082F01LogP5 q11EdgeS004G033082F01LogP4_exact hBridge19
theorem q11EdgeS004G033082F01LogP6_exact : (q11EdgeS004G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F01LogP6 := by
  have hBridge1 : q11EdgeS004G033082F01LogP6 = N3.frac (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201) (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625) := rfl
  have hBridge2 : q11EdgeS004G033082F01LogP5 = N3.frac (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249) (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625) := rfl
  have hBridge3 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hInt4 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge8 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge10 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge9.trans hBridge8
  have hInt11 : (654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3720031955686784336401868732232307722186290586857386478478555642667432210010400113101401881229730807514092898445249 : Int) * (82055809472875183994049 : Int) * (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 : Int) = (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201 : Int) * 654895547626974708723622923488264441140112416345858626938757770283335770240266657014359049047630302539297618785892587890625 * 3657921722420192356857025 := rfl
  have hBridge15 : (q11EdgeS004G033082F01LogP5 * (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201) (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201 : Int) * 2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 = (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201 : Int) * 2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F01LogP5 * (q11EdgeS004G033082F01LogY ^ 2)) = q11EdgeS004G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01LogY ^ 2) 5 q11EdgeS004G033082F01LogP5 q11EdgeS004G033082F01LogP6 q11EdgeS004G033082F01LogP5_exact hBridge19
def q11EdgeS004G033082F01LogPositive : QI := ⟨((2716639804011 : Rat) / 1099511627776), ((679159951025 : Rat) / 274877906944)⟩
theorem q11EdgeS004G033082F01LogPositive_exact : logPos q11EdgeS004G033082F01LogArgument q11EdgeS004G033082F01LogK = q11EdgeS004G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082F01LogArgument q11EdgeS004G033082F01LogK q11EdgeS004G033082F01LogDown q11EdgeS004G033082F01LogUp q11EdgeS004G033082F01LogY q11EdgeS004G033082F01LogH0 q11EdgeS004G033082F01LogP6 q11EdgeS004G033082F01LogPositive
    q11EdgeS004G033082F01LogDown_exact q11EdgeS004G033082F01LogUp_exact q11EdgeS004G033082F01LogY_exact q11EdgeS004G033082F01LogH0_exact q11EdgeS004G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01LogDown = N3.frac (813057775519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F01LogUp = N3.frac (25408055485) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G033082F01LogY = N3.frac (-286453852257) (1912569403295) := rfl
  have hBridge7 : q11EdgeS004G033082F01LogH0 = N3.frac (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068) (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125) := rfl
  have hBridge8 : q11EdgeS004G033082F01LogP6 = N3.frac (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201) (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (813057775519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813057775518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1912569403295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912569403294 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-286453852257 : Int) * 1 < (0 : Int) * 1912569403295 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286453852256 rfl
  have hBridge16 : q11EdgeS004G033082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082F01LogY) = N3.frac (286453852257) (1912569403295) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-286453852257) (1912569403295))
  have hInt18 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-286453852257 : Int) * (50809180192055993666336640641752414856452047012467023456955816537392499026543893254371640195804656142673085464892456664199068 : Int) * (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) = (-14554485396034498494768123812818247910863086538114446974423374869379028232169620719613352740019789521925963536810637941680254886109096476 : Int) * 1912569403295 * 50426957167277052571718965108596361967788656058631114274284348311816854308500532590105646776667533295525916646513729267578125 := rfl
  have hBridge22 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0) = N3.frac (-14554485396034498494768123812818247910863086538114446974423374869379028232169620719613352740019789521925963536810637941680254886109096476) (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14554485396034498494768123812818247910863086538114446974423374869379028232169620719613352740019789521925963536810637941680254886109096476 : Int) * (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) = (-29108970792068996989536247625636495821726173076228893948846749738758056464339241439226705480039579043851927073621275883360509772218192952 : Int) * 1 * 96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) = N3.frac (-29108970792068996989536247625636495821726173076228893948846749738758056464339241439226705480039579043851927073621275883360509772218192952) (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4581668351848461354112188838610710299718035954490898326126426246867413453173613523216908034827827582758399713791444231813442705673689319068275246982152099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286453852257 : Int) * (305250233388842034841113567211185907193215046861616195400142969897861800592235652180907736713101810434180830961576882811315067962168323201 : Int) * (4581668351848461354112188838610710299718035954490898326126426246867413453173613523216908034827827582758399713791444231813442705673689319068275246982152099609375 : Int) = (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 1912569403295 * 2395556649580978443837313755080867380146612163149641131217700502530831193542323086678555802587862282660902915430817373460486955464928384199462890625 := rfl
  have hBridge32 : ((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) = N3.frac (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657) (4581668351848461354112188838610710299718035954490898326126426246867413453173613523216908034827827582758399713791444231813442705673689319068275246982152099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1912569403295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-286453852257 : Int) * (-286453852257 : Int) * (3657921722420192356857025 : Int) = (82055809472875183994049 : Int) * 1912569403295 * 1912569403295 := rfl
  have hBridge37 : (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) = N3.frac (82055809472875183994049) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082F01LogY ^ 2) = (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogY) := pow_two q11EdgeS004G033082F01LogY
  have hBridge39 : (q11EdgeS004G033082F01LogY ^ 2) = N3.frac (82055809472875183994049) (3657921722420192356857025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3657921722420192356857025 - (82055809472875183994049 : Int) * 1) * (3657921722420192356857025 : Int) = (3575865912947317172862976 : Int) * 1 * 3657921722420192356857025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2)) = N3.frac (3575865912947317172862976) (3657921722420192356857025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4581668351848461354112188838610710299718035954490898326126426246867413453173613523216908034827827582758399713791444231813442705673689319068275246982152099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3657921722420192356857025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4478890727318421442445232814674891113386059282793358048798387621688833587844589138017419150885380778000285416230852809643467685624560816731949157580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3575865912947317172862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 3657921722420192356857025 * (4478890727318421442445232814674891113386059282793358048798387621688833587844589138017419150885380778000285416230852809643467685624560816731949157580800000000000 : Int) = (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 4581668351848461354112188838610710299718035954490898326126426246867413453173613523216908034827827582758399713791444231813442705673689319068275246982152099609375 * (3575865912947317172862976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))) = N3.frac (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657) (4478890727318421442445232814674891113386059282793358048798387621688833587844589138017419150885380778000285416230852809643467685624560816731949157580800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4478890727318421442445232814674891113386059282793358048798387621688833587844589138017419150885380778000285416230852809643467685624560816731949157580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * (2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 : Int) = (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 1 * 4478890727318421442445232814674891113386059282793358048798387621688833587844589138017419150885380778000285416230852809643467685624560816731949157580800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2)))) = N3.frac (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657) (2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G033082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G033082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G033082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25408055485 : Int) * 1099511627776 - (813057775519 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813057775519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (813057775519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (813057775519 : Int) = (1 : Int) * 1099511627776 * (813057775519 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) / q11EdgeS004G033082F01LogDown) = N3.frac (1) (813057775519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29108970792068996989536247625636495821726173076228893948846749738758056464339241439226705480039579043851927073621275883360509772218192952 : Int) * 2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 - (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875) * (3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000 : Int) = (-946270694816403367382915283718099075972623111912256526097044943660137950164245665568393512804168178837313469616938171633641362508885168581282341573134360358203 : Int) * 96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 * 2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) = N3.frac (-946270694816403367382915283718099075972623111912256526097044943660137950164245665568393512804168178837313469616938171633641362508885168581282341573134360358203) (3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-946270694816403367382915283718099075972623111912256526097044943660137950164245665568393512804168178837313469616938171633641362508885168581282341573134360358203 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000) * (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Int) = (378242902747986680757666982132232802204117753548961199888436422996903745899540960060216315432885946680361623023849327661170003681513483658197751823606496223635690043921 : Int) * 3135223509122895009711662970272423779370241497955350634158871335182183511491212396612193405619766544600199791361596966750427379937192571712364410306560000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogK : Rat) * L2.lo)) = N3.frac (378242902747986680757666982132232802204117753548961199888436422996903745899540960060216315432885946680361623023849327661170003681513483658197751823606496223635690043921) (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29108970792068996989536247625636495821726173076228893948846749738758056464339241439226705480039579043851927073621275883360509772218192952 : Int) * 2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 + (87440105256582124680687592251271287376885736586526737161390997295799302607052266611157784648563120802312056775089035632579049285912878919584679314657 : Int) * 96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875) * (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) = (-4731353472857855363322426673060869088345317536284882318273850398041215788680038091343235831464631909106683656852322063316960313688319152903631402991486291385817 : Int) * 96445055379401595937038886290183068883741381928726096762088973013889501642132813462048057676661064283623547293830670627317071921044921875 * 2239445363659210721222616407337445556693029641396679024399193810844416793922294569008709575442690389000142708115426404821733842812280408365974578790400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) = N3.frac (-4731353472857855363322426673060869088345317536284882318273850398041215788680038091343235831464631909106683656852322063316960313688319152903631402991486291385817) (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813057775519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4731353472857855363322426673060869088345317536284882318273850398041215788680038091343235831464631909106683656852322063316960313688319152903631402991486291385817 : Int) * 813057775519 + (1 : Int) * 15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000) * (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) = (-4731353472838574916080398979604588024004530380656264568792856699665773001457375949050956036054806631671264613311389790257934299065781861121889191100286291385817 : Int) * 15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 * 813057775519 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) / q11EdgeS004G033082F01LogDown)) = N3.frac (-4731353472838574916080398979604588024004530380656264568792856699665773001457375949050956036054806631671264613311389790257934299065781861121889191100286291385817) (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4731353472838574916080398979604588024004530380656264568792856699665773001457375949050956036054806631671264613311389790257934299065781861121889191100286291385817 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000) * (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Int) = (378242902760129668266425594526455119157758558610586849666559204721454759200781485504500057602767377446450945317654956555723485217703678200380672374037447022849022936559 : Int) * 15676117545614475048558314851362118896851207489776753170794356675910917557456061983060967028098832723000998956807984833752136899685962858561822051532800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) / q11EdgeS004G033082F01LogDown)) + ((q11EdgeS004G033082F01LogK : Rat) * L2.hi)) = N3.frac (378242902760129668266425594526455119157758558610586849666559204721454759200781485504500057602767377446450945317654956555723485217703678200380672374037447022849022936559) (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2716639804011 : Int) * 153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 ≤ (378242902747986680757666982132232802204117753548961199888436422996903745899540960060216315432885946680361623023849327661170003681513483658197751823606496223635690043921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123862065066104677387501914656119001553671013643185489911497176619066197007784301315320962839041764015461212382682438523677046207877780843620869545674485000575643549696 rfl
  have hInt115 : (378242902747986680757666982132232802204117753548961199888436422996903745899540960060216315432885946680361623023849327661170003681513483658197751823606496223635690043921 : Int) * 1099511627776 < ((2716639804011 : Int)+1) * 153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29225020340286680508575378814214190798391559499165615272041462794126357264247553988008793294735899295095418054895538368433665703117950197021923926325514999424356450303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogK : Rat) * L2.lo))) = N3.frac (2716639804011) 1099511627776 := root129_rdn_cert (2716639804011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2716639804100 : Int)-1) * 153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 < (378242902760129668266425594526455119157758558610586849666559204721454759200781485504500057602767377446450945317654956555723485217703678200380672374037447022849022936559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3554511122482153163128420590601177495282757413761201310326005855318992410943982241328685605324849761390881477698416562376252645907520017071655544094274067145670262783 rfl
  have hInt119 : (378242902760129668266425594526455119157758558610586849666559204721454759200781485504500057602767377446450945317654956555723485217703678200380672374037447022849022936559 : Int) * 1099511627776 ≤ (2716639804100 : Int) * 153087085406391357896077293470333192352062573142351105183538639413192554272031855303329756133777663310556630437577976892110711910995731040642793472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149532574283909204732948872879732014856779815728589903873212633557873561861087873062001070528452813549165748959879560329734459265088211023571137927905725932854329737216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) / q11EdgeS004G033082F01LogDown)) + ((q11EdgeS004G033082F01LogK : Rat) * L2.hi))) = N3.frac (2716639804100) 1099511627776 := root129_rup_cert (2716639804100 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082F01LogPositive.lo = N3.frac (2716639804011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G033082F01LogPositive.hi = N3.frac (679159951025) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2716639804011 : Int) * 1099511627776 = (2716639804011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogK : Rat) * L2.lo))) = q11EdgeS004G033082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2716639804100 : Int) * 274877906944 = (679159951025 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082F01LogY * q11EdgeS004G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F01LogY) * q11EdgeS004G033082F01LogP6) / ((1 : Rat) - (q11EdgeS004G033082F01LogY ^ 2))))) + ((q11EdgeS004G033082F01LogUp - q11EdgeS004G033082F01LogDown) / q11EdgeS004G033082F01LogDown)) + ((q11EdgeS004G033082F01LogK : Rat) * L2.hi))) = q11EdgeS004G033082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082F01LogValue : QI := ⟨((2716639804011 : Rat) / 1099511627776), ((679159951025 : Rat) / 274877906944)⟩
theorem q11EdgeS004G033082F01LogValue_exact : logI q11EdgeS004G033082F01LogArgument = q11EdgeS004G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082F01LogArgument q11EdgeS004G033082F01LogK q11EdgeS004G033082F01LogPositive q11EdgeS004G033082F01LogValue q11EdgeS004G033082F01LogK_exact q11EdgeS004G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01LogArgument = N3.frac (1988362872719022115613500122564639861065561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (1988362872719022115613500122564639861065561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1988362872719022115613500122564639861065560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F01LogPositive.lo = N3.frac (2716639804011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082F01LogPositive.hi = N3.frac (679159951025) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G033082F01LogValue.lo = N3.frac (2716639804011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082F01LogValue.hi = N3.frac (679159951025) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2716639804011 : Int) * 1099511627776 = (2716639804011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082F01LogPositive.lo = q11EdgeS004G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (679159951025 : Int) * 274877906944 = (679159951025 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G033082F01LogPositive.hi = q11EdgeS004G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082F01AtanMagnitude : Rat := ((1352283104734312844581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082F01AtanReduced : Rat := ((399616412787500000000 : Rat) / 1352283104734312844581)
def q11EdgeS004G033082F01AtanRatio : Rat := ((246182546415687155419 : Rat) / 5808748831724751378324)
def q11EdgeS004G033082F01AtanDown : Rat := ((11649693427 : Rat) / 274877906944)
def q11EdgeS004G033082F01AtanUp : Rat := ((46598773709 : Rat) / 1099511627776)
def q11EdgeS004G033082F01AtanIndex : Nat := 1
theorem q11EdgeS004G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082F01AtanArgument = q11EdgeS004G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082F01AtanArgument = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (1352283104734312844581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352283104734312844581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082F01AtanMagnitude = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1352283104734312844581 : Int) * 399616412787500000000 = (1352283104734312844581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082F01AtanArgument = q11EdgeS004G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082F01AtanMagnitude = q11EdgeS004G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G033082F01AtanMagnitude = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (1352283104734312844581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952666691946812844580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (1352283104734312844581 : Int) = (399616412787500000000 : Int) * 1 * (1352283104734312844581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082F01AtanMagnitude) = N3.frac (399616412787500000000) (1352283104734312844581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082F01AtanReduced = N3.frac (399616412787500000000) (1352283104734312844581) := rfl
  have hInt14 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 1352283104734312844581 = (399616412787500000000 : Int) * 1352283104734312844581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082F01AtanMagnitude) = q11EdgeS004G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082F01AtanIndex_exact : atIdx q11EdgeS004G033082F01AtanReduced = q11EdgeS004G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G033082F01AtanReduced = N3.frac (399616412787500000000) (1352283104734312844581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1352283104734312844581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352283104734312844580 rfl
  have hInt12 : (1 : Int) * 1352283104734312844581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1844648197565687155419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1352283104734312844581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352283104734312844580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (399616412787500000000 : Int) * 8 < (3 : Int) * 1352283104734312844581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859918011902938533742 rfl
  have hBridge25 : q11EdgeS004G033082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G033082F01AtanIndex]
theorem q11EdgeS004G033082F01AtanRatio_exact : (q11EdgeS004G033082F01AtanReduced - (q11EdgeS004G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082F01AtanReduced * ((q11EdgeS004G033082F01AtanIndex : Rat) / 4)) = q11EdgeS004G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G033082F01AtanReduced = N3.frac (399616412787500000000) (1352283104734312844581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G033082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G033082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5409132418937251378324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (1 : Int) * 1352283104734312844581) * (5409132418937251378324 : Int) = (246182546415687155419 : Int) * 1352283104734312844581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082F01AtanReduced - ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (246182546415687155419) (5409132418937251378324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (1352283104734312844581 : Int) = (99904103196875000000 : Int) * 1352283104734312844581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082F01AtanReduced * ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (99904103196875000000) (1352283104734312844581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1352283104734312844581 + (99904103196875000000 : Int) * 1) * (1352283104734312844581 : Int) = (1452187207931187844581 : Int) * 1 * 1352283104734312844581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082F01AtanReduced * ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1452187207931187844581) (1352283104734312844581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5409132418937251378324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1352283104734312844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5808748831724751378324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452187207931187844581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (246182546415687155419 : Int) * 1352283104734312844581 * (5808748831724751378324 : Int) = (246182546415687155419 : Int) * 5409132418937251378324 * (1452187207931187844581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F01AtanReduced - ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F01AtanReduced * ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (246182546415687155419) (5808748831724751378324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082F01AtanRatio = N3.frac (246182546415687155419) (5808748831724751378324) := rfl
  have hInt35 : (5808748831724751378324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5808748831724751378324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (246182546415687155419 : Int) * 5808748831724751378324 = (246182546415687155419 : Int) * 5808748831724751378324 := rfl
  have hBridge38 : ((q11EdgeS004G033082F01AtanReduced - ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F01AtanReduced * ((q11EdgeS004G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082F01AtanDown_exact : rdn q11EdgeS004G033082F01AtanRatio = q11EdgeS004G033082F01AtanDown := by
  have hBridge1 : q11EdgeS004G033082F01AtanRatio = N3.frac (246182546415687155419) (5808748831724751378324) := rfl
  have hInt2 : 0 < (5808748831724751378324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46598773708 : Int) * 5808748831724751378324 ≤ (246182546415687155419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3401797775238617012752 rfl
  have hInt4 : (246182546415687155419 : Int) * 1099511627776 < ((46598773708 : Int)+1) * 5808748831724751378324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2406951056486134365571 rfl
  have hBridge5 : (rdn q11EdgeS004G033082F01AtanRatio) = N3.frac (46598773708) 1099511627776 := root129_rdn_cert (46598773708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46598773708 : Int) * 274877906944 = (11649693427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082F01AtanRatio) = q11EdgeS004G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082F01AtanUp_exact : rup q11EdgeS004G033082F01AtanRatio = q11EdgeS004G033082F01AtanUp := by
  have hBridge1 : q11EdgeS004G033082F01AtanRatio = N3.frac (246182546415687155419) (5808748831724751378324) := rfl
  have hInt2 : 0 < (5808748831724751378324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46598773709 : Int)-1) * 5808748831724751378324 < (246182546415687155419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3401797775238617012751 rfl
  have hInt4 : (246182546415687155419 : Int) * 1099511627776 ≤ (46598773709 : Int) * 5808748831724751378324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2406951056486134365572 rfl
  have hBridge5 : (rup q11EdgeS004G033082F01AtanRatio) = N3.frac (46598773709) 1099511627776 := root129_rup_cert (46598773709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F01AtanUp = N3.frac (46598773709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46598773709 : Int) * 1099511627776 = (46598773709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082F01AtanRatio) = q11EdgeS004G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082F01AtanH0 : Rat := ((8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G033082F01AtanH1 : Rat := ((37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G033082F01AtanH2 : Rat := ((298548898781107016033314944760140372721313910727935515234692727802818653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G033082F01AtanH3 : Rat := ((564401660778723746548361656837923255528911437999 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G033082F01AtanH4 : Rat := ((829915062772569774571535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F01AtanP1 : Rat := ((135715356943087004329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G033082F01AtanP2 : Rat := ((18418658110189513952380649982247264740241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G033082F01AtanP3 : Rat := ((2499694759837054214412976063671297163911514776024073027503289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G033082F01AtanP4 : Rat := ((339246966580049957491983940743326812735387588382231493646769082503090449204738081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G033082F01AtanP5 : Rat := ((46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G033082F01AtanP6 : Rat := ((6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G033082F01AtanH6_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 6 0 = q11EdgeS004G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082F01AtanH5_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 5 1 = q11EdgeS004G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-135715356943087004329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH6)) = q11EdgeS004G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 5 0 q11EdgeS004G033082F01AtanH6 q11EdgeS004G033082F01AtanH5 q11EdgeS004G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7bf9c8d96843bd7 : q11EdgeS004G033082F01AtanH4 = N3.frac (829915062772569774571535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanH4_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 4 2 = q11EdgeS004G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH4 = N3.frac (829915062772569774571535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7bf9c8d96843bd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-135715356943087004329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-135715356943087004329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH5) = N3.frac (-135715356943087004329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-135715356943087004329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829915062772569774571535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH5)) = N3.frac (829915062772569774571535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829915062772569774571535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829915062772569774571535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH5)) = q11EdgeS004G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 4 1 q11EdgeS004G033082F01AtanH5 q11EdgeS004G033082F01AtanH4 q11EdgeS004G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d36dd41b2fc529ca : q11EdgeS004G033082F01AtanH3 = N3.frac (564401660778723746548361656837923255528911437999) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanH3_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 3 3 = q11EdgeS004G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH3 = N3.frac (564401660778723746548361656837923255528911437999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d36dd41b2fc529ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH4 = N3.frac (829915062772569774571535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7bf9c8d96843bd7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-135715356943087004329 : Int) * (829915062772569774571535 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-112632218976623764388512437725259782665175015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH4) = N3.frac (-112632218976623764388512437725259782665175015) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-112632218976623764388512437725259782665175015 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564401660778723746548361656837923255528911437999 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH4)) = N3.frac (564401660778723746548361656837923255528911437999) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564401660778723746548361656837923255528911437999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564401660778723746548361656837923255528911437999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH4)) = q11EdgeS004G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 3 2 q11EdgeS004G033082F01AtanH4 q11EdgeS004G033082F01AtanH3 q11EdgeS004G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35c04c14a24c2537 : q11EdgeS004G033082F01AtanH2 = N3.frac (298548898781107016033314944760140372721313910727935515234692727802818653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanH2_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 2 4 = q11EdgeS004G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH2 = N3.frac (298548898781107016033314944760140372721313910727935515234692727802818653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_35c04c14a24c2537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH3 = N3.frac (564401660778723746548361656837923255528911437999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d36dd41b2fc529ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-135715356943087004329 : Int) * (564401660778723746548361656837923255528911437999 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-76597972851855601990583704946658437594949325838870487156820528097671 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH3) = N3.frac (-76597972851855601990583704946658437594949325838870487156820528097671) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-76597972851855601990583704946658437594949325838870487156820528097671 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298548898781107016033314944760140372721313910727935515234692727802818653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH3)) = N3.frac (298548898781107016033314944760140372721313910727935515234692727802818653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298548898781107016033314944760140372721313910727935515234692727802818653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298548898781107016033314944760140372721313910727935515234692727802818653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH3)) = q11EdgeS004G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 2 3 q11EdgeS004G033082F01AtanH3 q11EdgeS004G033082F01AtanH2 q11EdgeS004G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7fbdc0d2b49d8c37 : q11EdgeS004G033082F01AtanH1 = N3.frac (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanH1_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 1 5 = q11EdgeS004G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH1 = N3.frac (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7fbdc0d2b49d8c37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH2 = N3.frac (298548898781107016033314944760140372721313910727935515234692727802818653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_35c04c14a24c2537
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-135715356943087004329 : Int) * (298548898781107016033314944760140372721313910727935515234692727802818653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-40517670363043491352255100841465949011072705737467433232364187901744137331697121660212948837 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH2) = N3.frac (-40517670363043491352255100841465949011072705737467433232364187901744137331697121660212948837) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-40517670363043491352255100841465949011072705737467433232364187901744137331697121660212948837 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH2)) = N3.frac (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH2)) = q11EdgeS004G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 1 4 q11EdgeS004G033082F01AtanH2 q11EdgeS004G033082F01AtanH1 q11EdgeS004G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0623dc06547773e0 : q11EdgeS004G033082F01AtanH0 = N3.frac (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanH0_exact : hsum (-q11EdgeS004G033082F01AtanDown ^ 2) 0 6 = q11EdgeS004G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge8 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (-135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F01AtanH0 = N3.frac (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0623dc06547773e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F01AtanH1 = N3.frac (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7fbdc0d2b49d8c37
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-135715356943087004329 : Int) * (37603907172298259382888621220963842467220063209209034478523511316167222282294765208608970559643 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5103427684343167776517632232861708533506657775215948385048067024556876101731244205453209200640915784158271493694547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH1) = N3.frac (-5103427684343167776517632232861708533506657775215948385048067024556876101731244205453209200640915784158271493694547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5103427684343167776517632232861708533506657775215948385048067024556876101731244205453209200640915784158271493694547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH1)) = N3.frac (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F01AtanDown ^ 2)) * q11EdgeS004G033082F01AtanH1)) = q11EdgeS004G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F01AtanDown ^ 2) 0 5 q11EdgeS004G033082F01AtanH1 q11EdgeS004G033082F01AtanH0 q11EdgeS004G033082F01AtanH1_exact hBridge33
theorem q11EdgeS004G033082F01AtanP0_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9477da1da8b0f979 : q11EdgeS004G033082F01AtanP1 = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP1_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP1 = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9477da1da8b0f979
  have hBridge2 : q11EdgeS004G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP0 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135715356943087004329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (135715356943087004329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP0 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 0 q11EdgeS004G033082F01AtanP0 q11EdgeS004G033082F01AtanP1 q11EdgeS004G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_556d18f9dcdaec33 : q11EdgeS004G033082F01AtanP2 = N3.frac (18418658110189513952380649982247264740241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP2_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP2 = N3.frac (18418658110189513952380649982247264740241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_556d18f9dcdaec33
  have hBridge2 : q11EdgeS004G033082F01AtanP1 = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9477da1da8b0f979
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135715356943087004329 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (18418658110189513952380649982247264740241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP1 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (18418658110189513952380649982247264740241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18418658110189513952380649982247264740241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (18418658110189513952380649982247264740241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP1 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 1 q11EdgeS004G033082F01AtanP1 q11EdgeS004G033082F01AtanP2 q11EdgeS004G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_707aa0412275bb93 : q11EdgeS004G033082F01AtanP3 = N3.frac (2499694759837054214412976063671297163911514776024073027503289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP3_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP3 = N3.frac (2499694759837054214412976063671297163911514776024073027503289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_707aa0412275bb93
  have hBridge2 : q11EdgeS004G033082F01AtanP2 = N3.frac (18418658110189513952380649982247264740241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_556d18f9dcdaec33
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18418658110189513952380649982247264740241 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2499694759837054214412976063671297163911514776024073027503289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP2 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (2499694759837054214412976063671297163911514776024073027503289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2499694759837054214412976063671297163911514776024073027503289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2499694759837054214412976063671297163911514776024073027503289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP2 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 2 q11EdgeS004G033082F01AtanP2 q11EdgeS004G033082F01AtanP3 q11EdgeS004G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afc38b51dad5748e : q11EdgeS004G033082F01AtanP4 = N3.frac (339246966580049957491983940743326812735387588382231493646769082503090449204738081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP4_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP4 = N3.frac (339246966580049957491983940743326812735387588382231493646769082503090449204738081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afc38b51dad5748e
  have hBridge2 : q11EdgeS004G033082F01AtanP3 = N3.frac (2499694759837054214412976063671297163911514776024073027503289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_707aa0412275bb93
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2499694759837054214412976063671297163911514776024073027503289 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (339246966580049957491983940743326812735387588382231493646769082503090449204738081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP3 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (339246966580049957491983940743326812735387588382231493646769082503090449204738081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339246966580049957491983940743326812735387588382231493646769082503090449204738081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (339246966580049957491983940743326812735387588382231493646769082503090449204738081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP3 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 3 q11EdgeS004G033082F01AtanP3 q11EdgeS004G033082F01AtanP4 q11EdgeS004G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b74147cce7418abf : q11EdgeS004G033082F01AtanP5 = N3.frac (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP5_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP5 = N3.frac (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b74147cce7418abf
  have hBridge2 : q11EdgeS004G033082F01AtanP4 = N3.frac (339246966580049957491983940743326812735387588382231493646769082503090449204738081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afc38b51dad5748e
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339246966580049957491983940743326812735387588382231493646769082503090449204738081 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP4 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP4 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 4 q11EdgeS004G033082F01AtanP4 q11EdgeS004G033082F01AtanP5 q11EdgeS004G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be83674935a862f2 : q11EdgeS004G033082F01AtanP6 = N3.frac (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanP6_exact : (q11EdgeS004G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G033082F01AtanP6 = N3.frac (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_be83674935a862f2
  have hBridge2 : q11EdgeS004G033082F01AtanP5 = N3.frac (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b74147cce7418abf
  have hBridge3 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11649693427 : Int) * (11649693427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (135715356943087004329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F01AtanDown ^ 2) = (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanDown) := pow_two q11EdgeS004G033082F01AtanDown
  have hBridge10 : (q11EdgeS004G033082F01AtanDown ^ 2) = N3.frac (135715356943087004329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46041023161270987918489160250542427721328793675316258130809427037230941121476366174699213203358152649 : Int) * (135715356943087004329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F01AtanP5 * (q11EdgeS004G033082F01AtanDown ^ 2)) = N3.frac (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F01AtanP5 * (q11EdgeS004G033082F01AtanDown ^ 2)) = q11EdgeS004G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F01AtanDown ^ 2) 5 q11EdgeS004G033082F01AtanP5 q11EdgeS004G033082F01AtanP6 q11EdgeS004G033082F01AtanP5_exact hBridge19
def q11EdgeS004G033082F01AtanSeries : QI := ⟨((97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093 : Rat) / (45045 * 2 ^ 494)), ((97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G033082F01AtanShifted : QI := ⟨((63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G033082F01AtanPositive : QI := ⟨((281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G033082F01AtanValue : QI := ⟨((1411181033669 : Rat) / 1099511627776), ((1411181033671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33679e13460541c0 : q11EdgeS004G033082F01AtanSeries.lo = N3.frac (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bd023d40c19e078 : q11EdgeS004G033082F01AtanSeries.hi = N3.frac (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanSeries_exact : atser q11EdgeS004G033082F01AtanRatio = q11EdgeS004G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082F01AtanRatio q11EdgeS004G033082F01AtanDown q11EdgeS004G033082F01AtanUp q11EdgeS004G033082F01AtanH0 q11EdgeS004G033082F01AtanP6 q11EdgeS004G033082F01AtanSeries
    q11EdgeS004G033082F01AtanDown_exact q11EdgeS004G033082F01AtanUp_exact q11EdgeS004G033082F01AtanH0_exact q11EdgeS004G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01AtanDown = N3.frac (11649693427) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G033082F01AtanUp = N3.frac (46598773709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082F01AtanH0 = N3.frac (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0623dc06547773e0
  have hBridge7 : q11EdgeS004G033082F01AtanP6 = N3.frac (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_be83674935a862f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11649693427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11649693427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11649693427 : Int) * (8527893539222336236632661989454489656129074377984957345642504223332407245038133428828948826622873627678027102657125293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (99347345310034217147483438992060711462646368044805471094406848542375284718607921370177577452827853508212357610152566760577549111 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) = N3.frac (99347345310034217147483438992060711462646368044805471094406848542375284718607921370177577452827853508212357610152566760577549111) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11649693427 : Int) * (6248473892356828147234616813769708143647287283719072031316027710768573993051230494588187774283398134849702108624905817521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) = N3.frac (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat)) = N3.frac (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((99347345310034217147483438992060711462646368044805471094406848542375284718607921370177577452827853508212357610152566760577549111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) - ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat))) = N3.frac (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((99347345310034217147483438992060711462646368044805471094406848542375284718607921370177577452827853508212357610152566760577549111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (72792805232570446405407703722236652052756174475522757557761866181890513565012063567065970185911062886782634287755605310868455134467 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (97584151320069945416140444373679488315136065503712138063021719356491426108007894035352862415797124545516592316908576928561378041010591068898427244373403 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) + ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat))) = N3.frac (97584151320069945416140444373679488315136065503712138063021719356491426108007894035352862415797124545516592316908576928561378041010591068898427244373403) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46598773709 : Int) * 274877906944 - (11649693427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G033082F01AtanUp - q11EdgeS004G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((97584151320069945416140444373679488315136065503712138063021719356491426108007894035352862415797124545516592316908576928561378041010591068898427244373403 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) + ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F01AtanUp - q11EdgeS004G033082F01AtanDown)) = N3.frac (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082F01AtanSeries.lo = N3.frac (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33679e13460541c0
  have hBridge52 : q11EdgeS004G033082F01AtanSeries.hi = N3.frac (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd023d40c19e078
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) - ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat))) = q11EdgeS004G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanH0) + ((q11EdgeS004G033082F01AtanDown * q11EdgeS004G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F01AtanUp - q11EdgeS004G033082F01AtanDown)) = q11EdgeS004G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1dfe27d1341ff348 : q11EdgeS004G033082F01AtanShifted.lo = N3.frac (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96561ebe339dcad9 : q11EdgeS004G033082F01AtanShifted.hi = N3.frac (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanShifted_exact : atanS q11EdgeS004G033082F01AtanReduced = q11EdgeS004G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082F01AtanReduced q11EdgeS004G033082F01AtanRatio q11EdgeS004G033082F01AtanIndex q11EdgeS004G033082F01AtanSeries q11EdgeS004G033082F01AtanShifted
    q11EdgeS004G033082F01AtanIndex_exact q11EdgeS004G033082F01AtanRatio_exact q11EdgeS004G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082F01AtanSeries.lo = N3.frac (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33679e13460541c0
  have hBridge9 : q11EdgeS004G033082F01AtanSeries.hi = N3.frac (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd023d40c19e078
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (97584151320069944911686304111966294725660678708612139337421430241118716232718161394851603410263524025749418928544911123157722426864246264580033162517093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G033082F01AtanSeries.lo) = N3.frac (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (97584151322165334237637763566306322934420236015709563668919974846115728573421775426269215020995734201798287024792387986849650680051619301241527863862683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G033082F01AtanSeries.hi) = N3.frac (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082F01AtanShifted.lo = N3.frac (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1dfe27d1341ff348
  have hBridge21 : q11EdgeS004G033082F01AtanShifted.hi = N3.frac (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96561ebe339dcad9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G033082F01AtanSeries.lo) = q11EdgeS004G033082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G033082F01AtanSeries.hi) = q11EdgeS004G033082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e84e96ba57117223 : q11EdgeS004G033082F01AtanPositive.lo = N3.frac (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f577c9cee5d5d7ae : q11EdgeS004G033082F01AtanPositive.hi = N3.frac (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F01AtanPositive_exact : atanP q11EdgeS004G033082F01AtanMagnitude = q11EdgeS004G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082F01AtanMagnitude q11EdgeS004G033082F01AtanReduced q11EdgeS004G033082F01AtanShifted q11EdgeS004G033082F01AtanPositive
    q11EdgeS004G033082F01AtanReduced_exact q11EdgeS004G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01AtanMagnitude = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (1352283104734312844581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952666691946812844580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082F01AtanShifted.lo = N3.frac (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1dfe27d1341ff348
  have hBridge24 : q11EdgeS004G033082F01AtanShifted.hi = N3.frac (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96561ebe339dcad9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (63132435305034490143181339089908732703172990186667256841946153677135019815029694508378522002383891426794404349268505471589126526288644697980893990934868798777769624747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F01AtanShifted.hi) = N3.frac (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (63132435304834658244438733098331934105553903790805402341117315125125216018187624558628653137363380005357496460651169876705555274692069078486640529084677779212642777941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F01AtanShifted.lo) = N3.frac (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082F01AtanPositive.lo = N3.frac (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e84e96ba57117223
  have hBridge46 : q11EdgeS004G033082F01AtanPositive.hi = N3.frac (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f577c9cee5d5d7ae
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F01AtanShifted.hi) = q11EdgeS004G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F01AtanShifted.lo) = q11EdgeS004G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082F01AtanValue_exact : atanI q11EdgeS004G033082F01AtanArgument = q11EdgeS004G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082F01AtanArgument q11EdgeS004G033082F01AtanMagnitude q11EdgeS004G033082F01AtanPositive q11EdgeS004G033082F01AtanValue
    q11EdgeS004G033082F01AtanMagnitude_exact q11EdgeS004G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01AtanArgument = N3.frac (1352283104734312844581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (1352283104734312844581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352283104734312844581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F01AtanPositive.lo = N3.frac (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e84e96ba57117223
  have hBridge10 : q11EdgeS004G033082F01AtanPositive.hi = N3.frac (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f577c9cee5d5d7ae
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1411181033669 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134171945173483624817470146695620848379406788862550270822303591931516258873714479007661910949213548203624840604593132167557630677842985767933592673717645503177601056768 rfl
  have hInt13 : (281998916917832774157000655167443000399169985160552546459861820999244797226497064946357680173529671221005397864606744963438788943413421714693052806594216839499238308693 : Int) * 1099511627776 < ((1411181033669 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85545497715553672155317427079430989499414466350486644006525666265866350462436055927211820945309882797772665820975244907950891297896921750225533854282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G033082F01AtanPositive.lo) = N3.frac (1411181033669) 1099511627776 := root129_rdn_cert (1411181033669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1411181033671 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134171999760407265696027516604268643708994963906517640254445262109458838849190505363358166806865106221905625882120449239098135281119987269129377210781535917718963748863 rfl
  have hInt17 : (281998916918032606056841848373464985481653009425289660150084765827319785597483281187094462085230935317116674412696697713329347727137839219564848878323107396655160788139 : Int) * 1099511627776 ≤ (1411181033671 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85545443128630031276760057170783194169826291306519274574383996087923770486960029571515565087658324779491880543447927836410386694619920249029749317218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G033082F01AtanPositive.hi) = N3.frac (1411181033671) 1099511627776 := root129_rup_cert (1411181033671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082F01AtanValue.lo = N3.frac (1411181033669) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082F01AtanValue.hi = N3.frac (1411181033671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1411181033669 : Int) * 1099511627776 = (1411181033669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082F01AtanPositive.lo) = q11EdgeS004G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1411181033671 : Int) * 1099511627776 = (1411181033671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082F01AtanPositive.hi) = q11EdgeS004G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082F01 : EV := ⟨⟨((1114674058639 : Rat) / 549755813888), ((557337029357 : Rat) / 274877906944)⟩, ⟨((2716639804011 : Rat) / 2199023255552), ((679159951025 : Rat) / 549755813888)⟩, ⟨((1411181033669 : Rat) / 1099511627776), ((1411181033671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082F01AtU_exact : edge q11EdgeS004G033082F01U q11EdgeS004G033082Y = q11EdgeS004G033082F01 := by
  refine q11Edge082_exact q11EdgeS004G033082F01U q11EdgeS004G033082Y q11EdgeS004G033082F01LogArgument q11EdgeS004G033082F01AtanArgument q11EdgeS004G033082F01LogValue q11EdgeS004G033082F01AtanValue q11EdgeS004G033082F01
    q11EdgeS004G033082F01LogArgument_exact q11EdgeS004G033082F01AtanArgument_exact q11EdgeS004G033082F01LogValue_exact q11EdgeS004G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F01U = N3.frac (1352283104734312844581) (409946365931480845000) := rfl
  have hBridge5 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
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
  have hInt17 : 0 < (409946365931480845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409946365931480844999 rfl
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (1352283104734312844581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352283104734312844581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082F01LogValue.lo = N3.frac (2716639804011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082F01LogValue.hi = N3.frac (679159951025) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2716639804011 : Int) * (2199023255552 : Int) = (2716639804011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) = N3.frac (2716639804011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (679159951025 : Int) * (549755813888 : Int) = (679159951025 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) = N3.frac (679159951025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082F01AtanValue.lo = N3.frac (1411181033669) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082F01AtanValue.hi = N3.frac (1411181033671) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2716639804011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (517616548459 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (517616548459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1352283104734312844581 : Int) * (517616548459 : Int) * (901481592212356508736227901440000 : Int) = (699964113211995416837127322050679 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (699964113211995416837127322050679) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (1411181033669 : Int) * (2817129975663614089800712192 : Int) = (3524569390428512747764609375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.lo) = N3.frac (3524569390428512747764609375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((699964113211995416837127322050679 : Int) * 2817129975663614089800712192 + (3524569390428512747764609375 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (1827826318149119496121802322050679 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.lo)) = N3.frac (1827826318149119496121802322050679) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((679159951025 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (129404137137 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (129404137137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1352283104734312844581 : Int) * (129404137137 : Int) * (225370398053089127184056975360000 : Int) = (174991028333087153289620291304597 : Int) * 409946365931480845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (174991028333087153289620291304597) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (1411181033671 : Int) * (2817129975663614089800712192 : Int) = (3524569390433507952924453125 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.hi) = N3.frac (3524569390433507952924453125) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((174991028333087153289620291304597 : Int) * 2817129975663614089800712192 + (3524569390433507952924453125 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (456956579567767789523576541304597 : Int) * 225370398053089127184056975360000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.hi)) = N3.frac (456956579567767789523576541304597) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2229348117278 : Int) * 901481592212356508736227901440000 ≤ (1827826318149119496121802322050679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560499163180959094041700575739904 rfl
  have hInt80 : (1827826318149119496121802322050679 : Int) * 1099511627776 < ((2229348117278 : Int)+1) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340982429031397414694527325700095 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.lo))) = N3.frac (2229348117278) 1099511627776 := root129_rdn_cert (2229348117278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2229348117428 : Int)-1) * 225370398053089127184056975360000 < (456956579567767789523576541304597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81753072229014712021820502966271 rfl
  have hInt84 : (456956579567767789523576541304597 : Int) * 1099511627776 ≤ (2229348117428 : Int) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143617325824074415162236472393728 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.hi))) = N3.frac (2229348117428) 1099511627776 := root129_rup_cert (2229348117428 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082F01.g.lo = N3.frac (1114674058639) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2229348117278 : Int) * 549755813888 = (1114674058639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.lo))) = q11EdgeS004G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082F01.g.hi = N3.frac (557337029357) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2229348117428 : Int) * 274877906944 = (557337029357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F01AtanValue.hi))) = q11EdgeS004G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082F01.l.lo = N3.frac (2716639804011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2716639804011 : Int) * 2199023255552 = (2716639804011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.lo) = q11EdgeS004G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082F01.l.hi = N3.frac (679159951025) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (679159951025 : Int) * 549755813888 = (679159951025 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F01LogValue.hi) = q11EdgeS004G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082F01.a.lo = N3.frac (1411181033669) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1411181033669 : Int) * 1099511627776 = (1411181033669 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082F01AtanValue.lo = q11EdgeS004G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082F01.a.hi = N3.frac (1411181033671) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1411181033671 : Int) * 1099511627776 = (1411181033671 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082F01AtanValue.hi = q11EdgeS004G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082F01_exact : edge (q11EdgeS004G033082X + frequencyEdge 1) q11EdgeS004G033082Y = q11EdgeS004G033082F01 := by
  rw [q11EdgeS004G033082F01U_exact]
  exact q11EdgeS004G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
