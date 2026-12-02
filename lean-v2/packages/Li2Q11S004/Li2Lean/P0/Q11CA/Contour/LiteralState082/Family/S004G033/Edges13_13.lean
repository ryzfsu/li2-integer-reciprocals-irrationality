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
def q11EdgeS004G033082F04U : Rat := ((2582122202528755379581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082F04LogArgument : Rat := ((6827048346161100407885813616159847391735561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082F04AtanArgument : Rat := ((2582122202528755379581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082F04U_exact : q11EdgeS004G033082X + frequencyEdge 4 = q11EdgeS004G033082F04U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 2 + (9 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (2582122202528755379581 : Int) * 409946365931480845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G033082X + frequencyEdge 4) = N3.frac (2582122202528755379581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082F04U = N3.frac (2582122202528755379581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2582122202528755379581 : Int) * 409946365931480845000 = (2582122202528755379581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X + frequencyEdge 4) = q11EdgeS004G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082F04LogArgument_exact : q11EdgeS004G033082F04U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082F04LogArgument := by
  have hBridge1 : q11EdgeS004G033082F04U = N3.frac (2582122202528755379581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2582122202528755379581 : Int) * (2582122202528755379581 : Int) * (168056022940427598817413414601914025000000 : Int) = (6667355068791950814365657366159847391735561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082F04U * q11EdgeS004G033082F04U) = N3.frac (6667355068791950814365657366159847391735561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04U ^ 2) = (q11EdgeS004G033082F04U * q11EdgeS004G033082F04U) := pow_two q11EdgeS004G033082F04U
  have hBridge8 : (q11EdgeS004G033082F04U ^ 2) = N3.frac (6667355068791950814365657366159847391735561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6667355068791950814365657366159847391735561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082F04U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082F04LogArgument = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 = (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082F04U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082F04AtanArgument_exact : q11EdgeS004G033082F04U / q11EdgeS004G033082Y = q11EdgeS004G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G033082F04U = N3.frac (2582122202528755379581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2582122202528755379581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (2582122202528755379581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082F04U / q11EdgeS004G033082Y) = N3.frac (2582122202528755379581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082F04AtanArgument = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2582122202528755379581 : Int) * 399616412787500000000 = (2582122202528755379581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082F04U / q11EdgeS004G033082Y) = q11EdgeS004G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082F04LogK : Int := 5
def q11EdgeS004G033082F04LogDown : Rat := ((1395817840357 : Rat) / 1099511627776)
def q11EdgeS004G033082F04LogUp : Rat := ((697908920179 : Rat) / 549755813888)
def q11EdgeS004G033082F04LogY : Rat := ((296306212581 : Rat) / 2495329468133)
theorem q11EdgeS004G033082F04LogK_exact : logRed q11EdgeS004G033082F04LogArgument = q11EdgeS004G033082F04LogK := by
  have hBridge1 : q11EdgeS004G033082F04LogArgument = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-71568224724202008315780337772489708477959 : Int) * 6827048346161100407885813616159847391735561 + (2907362209887876765877001701261497761773869 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082F04LogArgument.num = (6827048346161100407885813616159847391735561 : Int) ∧ q11EdgeS004G033082F04LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (-71568224724202008315780337772489708477959) (2907362209887876765877001701261497761773869) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6827048346161100407885813616159847391735561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6827048346161100407885813616159847391735561 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6827048346161100407885813616159847391735561 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10755585468187366324314458534522497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6827048346161100407885813616159847391735561 : Int) * 1 * (10755585468187366324314458534522497600000000 : Int) = (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082F04LogArgument / pow2z (6 : Int)) = N3.frac (6827048346161100407885813616159847391735561) (10755585468187366324314458534522497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10755585468187366324314458534522497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10755585468187366324314458534522497599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6827048346161100407885813616159847391735561 : Int) * 3 ≤ (4 : Int) * 10755585468187366324314458534522497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22541196834266164073600393289610448224793317 rfl
  have hBridge42 : (q11EdgeS004G033082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10755585468187366324314458534522497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10755585468187366324314458534522497599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (6827048346161100407885813616159847391735561 : Int) * 3 < (2 : Int) * 10755585468187366324314458534522497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030025897891431424971476220565453024793316 rfl
  have hBridge46 : (q11EdgeS004G033082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 136 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6827048346161100407885813616159847391735561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G033082F04LogDown_exact : rdn (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK) = q11EdgeS004G033082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogArgument = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5377792734093683162157229267261248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6827048346161100407885813616159847391735561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK) = N3.frac (6827048346161100407885813616159847391735561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5377792734093683162157229267261248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1395817840357 : Int) * 5377792734093683162157229267261248800000000 ≤ (6827048346161100407885813616159847391735561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2829035087790090738548799768056783254542336 rfl
  have hInt18 : (6827048346161100407885813616159847391735561 : Int) * 1099511627776 < ((1395817840357 : Int)+1) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2548757646303592423608429499204465545457663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK)) = N3.frac (1395817840357) 1099511627776 := root129_rdn_cert (1395817840357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F04LogDown = N3.frac (1395817840357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1395817840357 : Int) * 1099511627776 = (1395817840357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK)) = q11EdgeS004G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F04LogUp_exact : rup (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK) = q11EdgeS004G033082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogArgument = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5377792734093683162157229267261248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6827048346161100407885813616159847391735561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (6827048346161100407885813616159847391735561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK) = N3.frac (6827048346161100407885813616159847391735561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5377792734093683162157229267261248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1395817840358 : Int)-1) * 5377792734093683162157229267261248800000000 < (6827048346161100407885813616159847391735561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2829035087790090738548799768056783254542335 rfl
  have hInt18 : (6827048346161100407885813616159847391735561 : Int) * 1099511627776 ≤ (1395817840358 : Int) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2548757646303592423608429499204465545457664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK)) = N3.frac (1395817840358) 1099511627776 := root129_rup_cert (1395817840358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F04LogUp = N3.frac (697908920179) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1395817840358 : Int) * 549755813888 = (697908920179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082F04LogArgument / pow2z q11EdgeS004G033082F04LogK)) = q11EdgeS004G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F04LogY_exact : logCoordinate q11EdgeS004G033082F04LogDown = q11EdgeS004G033082F04LogY := by
  have hBridge1 : q11EdgeS004G033082F04LogDown = N3.frac (1395817840357) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1395817840357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (296306212581 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082F04LogDown - (1 : Rat)) = N3.frac (296306212581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1395817840357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2495329468133 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082F04LogDown + (1 : Rat)) = N3.frac (2495329468133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296306212581 : Int) * 1099511627776 * (2495329468133 : Int) = (296306212581 : Int) * 1099511627776 * (2495329468133 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082F04LogDown - (1 : Rat)) / (q11EdgeS004G033082F04LogDown + (1 : Rat))) = N3.frac (296306212581) (2495329468133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082F04LogDown = ((q11EdgeS004G033082F04LogDown - (1 : Rat)) / (q11EdgeS004G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082F04LogDown = N3.frac (296306212581) (2495329468133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt23 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296306212581 : Int) * 2495329468133 = (296306212581 : Int) * 2495329468133 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082F04LogDown = q11EdgeS004G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082F04LogH0 : Rat := ((3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308 : Rat) / 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865)
def q11EdgeS004G033082F04LogH1 : Rat := ((583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489 : Rat) / 1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355)
def q11EdgeS004G033082F04LogH2 : Rat := ((18778387037833831978996991255955580453889174549754825113866698386179340648288 : Rat) / 92945442976444686272228974467322557459638393235234063449219871314187503141065)
def q11EdgeS004G033082F04LogH3 : Rat := ((431216650486837422864133778840200945276661896604615 : Rat) / 2985398474520902210369894720360298014771192717083517)
def q11EdgeS004G033082F04LogH4 : Rat := ((69283537044388998151696628 : Rat) / 616440246298759145588063211)
def q11EdgeS004G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F04LogP1 : Rat := ((87797371614096762681561 : Rat) / 6226669154532920662505689)
def q11EdgeS004G033082F04LogP2 : Rat := ((7708378462343803983218765888235450875489396721 : Rat) / 38771408760011717017790840524159714477547957364721)
def q11EdgeS004G033082F04LogP3 : Rat := ((676775368400498747115534852882404272075626944279566316848946120561481 : Rat) / 241416735003752431875919414200837811583476346065543021946025639777110397769)
def q11EdgeS004G033082F04LogP4 : Rat := ((59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841 : Rat) / 1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841)
def q11EdgeS004G033082F04LogP5 : Rat := ((5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801 : Rat) / 9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449)
def q11EdgeS004G033082F04LogP6 : Rat := ((458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361 : Rat) / 58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361)
theorem q11EdgeS004G033082F04LogH6_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 6 0 = q11EdgeS004G033082F04LogH6 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082F04LogH5_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 5 1 = q11EdgeS004G033082F04LogH5 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6226669154532920662505689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH6)) = q11EdgeS004G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 5 0 q11EdgeS004G033082F04LogH6 q11EdgeS004G033082F04LogH5 q11EdgeS004G033082F04LogH6_exact hBridge32
theorem q11EdgeS004G033082F04LogH4_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 4 2 = q11EdgeS004G033082F04LogH4 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH4 = N3.frac (69283537044388998151696628) (616440246298759145588063211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68493360699862127287562579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (1 : Int) * (68493360699862127287562579 : Int) = (87797371614096762681561 : Int) * 6226669154532920662505689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH5) = N3.frac (87797371614096762681561) (68493360699862127287562579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68493360699862127287562579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (616440246298759145588063211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68493360699862127287562579 + (87797371614096762681561 : Int) * 9) * (616440246298759145588063211 : Int) = (69283537044388998151696628 : Int) * 9 * 68493360699862127287562579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH5)) = N3.frac (69283537044388998151696628) (616440246298759145588063211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616440246298759145588063211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (616440246298759145588063211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69283537044388998151696628 : Int) * 616440246298759145588063211 = (69283537044388998151696628 : Int) * 616440246298759145588063211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH5)) = q11EdgeS004G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 4 1 q11EdgeS004G033082F04LogH5 q11EdgeS004G033082F04LogH4 q11EdgeS004G033082F04LogH5_exact hBridge32
theorem q11EdgeS004G033082F04LogH3_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 3 3 = q11EdgeS004G033082F04LogH3 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH3 = N3.frac (431216650486837422864133778840200945276661896604615) (2985398474520902210369894720360298014771192717083517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH4 = N3.frac (69283537044388998151696628) (616440246298759145588063211) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616440246298759145588063211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (426485496360128887195699245765756859253027531011931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (69283537044388998151696628 : Int) * (426485496360128887195699245765756859253027531011931 : Int) = (675879160958362238347790439206298003376337941812 : Int) * 6226669154532920662505689 * 616440246298759145588063211 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH4) = N3.frac (675879160958362238347790439206298003376337941812) (426485496360128887195699245765756859253027531011931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426485496360128887195699245765756859253027531011931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2985398474520902210369894720360298014771192717083517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 426485496360128887195699245765756859253027531011931 + (675879160958362238347790439206298003376337941812 : Int) * 7) * (2985398474520902210369894720360298014771192717083517 : Int) = (431216650486837422864133778840200945276661896604615 : Int) * 7 * 426485496360128887195699245765756859253027531011931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH4)) = N3.frac (431216650486837422864133778840200945276661896604615) (2985398474520902210369894720360298014771192717083517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2985398474520902210369894720360298014771192717083517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2985398474520902210369894720360298014771192717083517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431216650486837422864133778840200945276661896604615 : Int) * 2985398474520902210369894720360298014771192717083517 = (431216650486837422864133778840200945276661896604615 : Int) * 2985398474520902210369894720360298014771192717083517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH4)) = q11EdgeS004G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 3 2 q11EdgeS004G033082F04LogH4 q11EdgeS004G033082F04LogH3 q11EdgeS004G033082F04LogH4_exact hBridge32
theorem q11EdgeS004G033082F04LogH2_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 2 4 = q11EdgeS004G033082F04LogH2 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH2 = N3.frac (18778387037833831978996991255955580453889174549754825113866698386179340648288) (92945442976444686272228974467322557459638393235234063449219871314187503141065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH3 = N3.frac (431216650486837422864133778840200945276661896604615) (2985398474520902210369894720360298014771192717083517) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2985398474520902210369894720360298014771192717083517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18589088595288937254445794893464511491927678647046812689843974262837500628213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (431216650486837422864133778840200945276661896604615 : Int) * (18589088595288937254445794893464511491927678647046812689843974262837500628213 : Int) = (37859688508978944910239272498213792392299180541602484804544824668368004015 : Int) * 6226669154532920662505689 * 2985398474520902210369894720360298014771192717083517 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH3) = N3.frac (37859688508978944910239272498213792392299180541602484804544824668368004015) (18589088595288937254445794893464511491927678647046812689843974262837500628213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18589088595288937254445794893464511491927678647046812689843974262837500628213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92945442976444686272228974467322557459638393235234063449219871314187503141065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18589088595288937254445794893464511491927678647046812689843974262837500628213 + (37859688508978944910239272498213792392299180541602484804544824668368004015 : Int) * 5) * (92945442976444686272228974467322557459638393235234063449219871314187503141065 : Int) = (18778387037833831978996991255955580453889174549754825113866698386179340648288 : Int) * 5 * 18589088595288937254445794893464511491927678647046812689843974262837500628213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH3)) = N3.frac (18778387037833831978996991255955580453889174549754825113866698386179340648288) (92945442976444686272228974467322557459638393235234063449219871314187503141065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92945442976444686272228974467322557459638393235234063449219871314187503141065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92945442976444686272228974467322557459638393235234063449219871314187503141065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18778387037833831978996991255955580453889174549754825113866698386179340648288 : Int) * 92945442976444686272228974467322557459638393235234063449219871314187503141065 = (18778387037833831978996991255955580453889174549754825113866698386179340648288 : Int) * 92945442976444686272228974467322557459638393235234063449219871314187503141065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH3)) = q11EdgeS004G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 2 3 q11EdgeS004G033082F04LogH3 q11EdgeS004G033082F04LogH2 q11EdgeS004G033082F04LogH3_exact hBridge32
theorem q11EdgeS004G033082F04LogH1_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 1 5 = q11EdgeS004G033082F04LogH1 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH1 = N3.frac (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489) (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH2 = N3.frac (18778387037833831978996991255955580453889174549754825113866698386179340648288) (92945442976444686272228974467322557459638393235234063449219871314187503141065) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92945442976444686272228974467322557459638393235234063449219871314187503141065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (18778387037833831978996991255955580453889174549754825113866698386179340648288 : Int) * (578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785 : Int) = (1648693025074034670926807009430056752092259780792756107152677454363757981448581513039419235043817568 : Int) * 6226669154532920662505689 * 92945442976444686272228974467322557459638393235234063449219871314187503141065 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH2) = N3.frac (1648693025074034670926807009430056752092259780792756107152677454363757981448581513039419235043817568) (578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785 + (1648693025074034670926807009430056752092259780792756107152677454363757981448581513039419235043817568 : Int) * 3) * (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 : Int) = (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489 : Int) * 3 * 578740522835826623646387042868624863747346815710283616412080556330941303896631707880073603460932018785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH2)) = N3.frac (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489) (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489 : Int) * 1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 = (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489 : Int) * 1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH2)) = q11EdgeS004G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 1 4 q11EdgeS004G033082F04LogH2 q11EdgeS004G033082F04LogH1 q11EdgeS004G033082F04LogH2_exact hBridge32
theorem q11EdgeS004G033082F04LogH0_exact : hsum (q11EdgeS004G033082F04LogY ^ 2) 0 6 = q11EdgeS004G033082F04LogH0 := by
  have hBridge1 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt2 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge6 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge8 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F04LogH0 = N3.frac (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308) (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F04LogH1 = N3.frac (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489) (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355) := rfl
  have hInt19 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87797371614096762681561 : Int) * (583686601911048727659167463896915034003623595052661884733538588694032577840977452419191861166063471489 : Int) * (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) = (17082049831384568931848649047899138687617005383660924503564102525918983554240395072077792528828863087659200545025868103171443 : Int) * 6226669154532920662505689 * 1736221568507479870939161128605874591242040447130850849236241668992823911689895123640220810382796056355 := rfl
  have hBridge23 : ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH1) = N3.frac (17082049831384568931848649047899138687617005383660924503564102525918983554240395072077792528828863087659200545025868103171443) (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 + (17082049831384568931848649047899138687617005383660924503564102525918983554240395072077792528828863087659200545025868103171443 : Int) * 1) * (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) = (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308 : Int) * 1 * 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH1)) = N3.frac (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308) (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308 : Int) * 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 = (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308 : Int) * 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F04LogY ^ 2) * q11EdgeS004G033082F04LogH1)) = q11EdgeS004G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 0 5 q11EdgeS004G033082F04LogH1 q11EdgeS004G033082F04LogH0 q11EdgeS004G033082F04LogH1_exact hBridge32
theorem q11EdgeS004G033082F04LogP0_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F04LogP0 := by
  have hBridge1 : q11EdgeS004G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082F04LogP1_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F04LogP1 := by
  have hBridge1 : q11EdgeS004G033082F04LogP1 = N3.frac (87797371614096762681561) (6226669154532920662505689) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87797371614096762681561 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 1 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP0 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87797371614096762681561 : Int) * 6226669154532920662505689 = (87797371614096762681561 : Int) * 6226669154532920662505689 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP0 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 0 q11EdgeS004G033082F04LogP0 q11EdgeS004G033082F04LogP1 q11EdgeS004G033082F04LogP0_exact hBridge19
theorem q11EdgeS004G033082F04LogP2_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F04LogP2 := by
  have hBridge1 : q11EdgeS004G033082F04LogP2 = N3.frac (7708378462343803983218765888235450875489396721) (38771408760011717017790840524159714477547957364721) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP1 = N3.frac (87797371614096762681561) (6226669154532920662505689) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38771408760011717017790840524159714477547957364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87797371614096762681561 : Int) * (87797371614096762681561 : Int) * (38771408760011717017790840524159714477547957364721 : Int) = (7708378462343803983218765888235450875489396721 : Int) * 6226669154532920662505689 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP1 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (7708378462343803983218765888235450875489396721) (38771408760011717017790840524159714477547957364721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38771408760011717017790840524159714477547957364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38771408760011717017790840524159714477547957364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7708378462343803983218765888235450875489396721 : Int) * 38771408760011717017790840524159714477547957364721 = (7708378462343803983218765888235450875489396721 : Int) * 38771408760011717017790840524159714477547957364721 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP1 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 1 q11EdgeS004G033082F04LogP1 q11EdgeS004G033082F04LogP2 q11EdgeS004G033082F04LogP1_exact hBridge19
theorem q11EdgeS004G033082F04LogP3_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F04LogP3 := by
  have hBridge1 : q11EdgeS004G033082F04LogP3 = N3.frac (676775368400498747115534852882404272075626944279566316848946120561481) (241416735003752431875919414200837811583476346065543021946025639777110397769) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP2 = N3.frac (7708378462343803983218765888235450875489396721) (38771408760011717017790840524159714477547957364721) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (38771408760011717017790840524159714477547957364721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241416735003752431875919414200837811583476346065543021946025639777110397769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7708378462343803983218765888235450875489396721 : Int) * (87797371614096762681561 : Int) * (241416735003752431875919414200837811583476346065543021946025639777110397769 : Int) = (676775368400498747115534852882404272075626944279566316848946120561481 : Int) * 38771408760011717017790840524159714477547957364721 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP2 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (676775368400498747115534852882404272075626944279566316848946120561481) (241416735003752431875919414200837811583476346065543021946025639777110397769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241416735003752431875919414200837811583476346065543021946025639777110397769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241416735003752431875919414200837811583476346065543021946025639777110397769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (676775368400498747115534852882404272075626944279566316848946120561481 : Int) * 241416735003752431875919414200837811583476346065543021946025639777110397769 = (676775368400498747115534852882404272075626944279566316848946120561481 : Int) * 241416735003752431875919414200837811583476346065543021946025639777110397769 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP2 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 2 q11EdgeS004G033082F04LogP2 q11EdgeS004G033082F04LogP3 q11EdgeS004G033082F04LogP2_exact hBridge19
theorem q11EdgeS004G033082F04LogP4_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F04LogP4 := by
  have hBridge1 : q11EdgeS004G033082F04LogP4 = N3.frac (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841) (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP3 = N3.frac (676775368400498747115534852882404272075626944279566316848946120561481) (241416735003752431875919414200837811583476346065543021946025639777110397769) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (241416735003752431875919414200837811583476346065543021946025639777110397769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (676775368400498747115534852882404272075626944279566316848946120561481 : Int) * (87797371614096762681561 : Int) * (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 : Int) = (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841 : Int) * 241416735003752431875919414200837811583476346065543021946025639777110397769 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP3 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841) (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841 : Int) * 1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 = (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841 : Int) * 1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP3 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 3 q11EdgeS004G033082F04LogP3 q11EdgeS004G033082F04LogP4 q11EdgeS004G033082F04LogP3_exact hBridge19
theorem q11EdgeS004G033082F04LogP5_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F04LogP5 := by
  have hBridge1 : q11EdgeS004G033082F04LogP5 = N3.frac (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801) (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP4 = N3.frac (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841) (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59419098518725827882904889993065986883450639006503275321662947217276429893602670900525551841 : Int) * (87797371614096762681561 : Int) * (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 : Int) = (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801 : Int) * 1503222137235913308172433877580843801941160560286450951719689756703743646484757682805385983015407841 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP4 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801) (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801 : Int) * 9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 = (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801 : Int) * 9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP4 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 4 q11EdgeS004G033082F04LogP4 q11EdgeS004G033082F04LogP5 q11EdgeS004G033082F04LogP4_exact hBridge19
theorem q11EdgeS004G033082F04LogP6_exact : (q11EdgeS004G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F04LogP6 := by
  have hBridge1 : q11EdgeS004G033082F04LogP6 = N3.frac (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361) (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361) := rfl
  have hBridge2 : q11EdgeS004G033082F04LogP5 = N3.frac (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801) (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449) := rfl
  have hBridge3 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hInt4 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge8 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge10 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge9.trans hBridge8
  have hInt11 : (9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5216840673623197999723812658617903954296014239066595363127245403127739497938410248579891519242105476454334480303801 : Int) * (87797371614096762681561 : Int) * (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 : Int) = (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361 : Int) * 9360066914337914354284370808359807479927129936266061037402905355908647478791477390029523543583470853378701249190789317707449 * 6226669154532920662505689 := rfl
  have hBridge15 : (q11EdgeS004G033082F04LogP5 * (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361) (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361 : Int) * 58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 = (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361 : Int) * 58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 := rfl
  have hBridge19 : (q11EdgeS004G033082F04LogP5 * (q11EdgeS004G033082F04LogY ^ 2)) = q11EdgeS004G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04LogY ^ 2) 5 q11EdgeS004G033082F04LogP5 q11EdgeS004G033082F04LogP6 q11EdgeS004G033082F04LogP5_exact hBridge19
def q11EdgeS004G033082F04LogPositive : QI := ⟨((4072976234037 : Rat) / 1099511627776), ((4072976234043 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F04LogPositive_exact : logPos q11EdgeS004G033082F04LogArgument q11EdgeS004G033082F04LogK = q11EdgeS004G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082F04LogArgument q11EdgeS004G033082F04LogK q11EdgeS004G033082F04LogDown q11EdgeS004G033082F04LogUp q11EdgeS004G033082F04LogY q11EdgeS004G033082F04LogH0 q11EdgeS004G033082F04LogP6 q11EdgeS004G033082F04LogPositive
    q11EdgeS004G033082F04LogDown_exact q11EdgeS004G033082F04LogUp_exact q11EdgeS004G033082F04LogY_exact q11EdgeS004G033082F04LogH0_exact q11EdgeS004G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04LogDown = N3.frac (1395817840357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F04LogUp = N3.frac (697908920179) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082F04LogY = N3.frac (296306212581) (2495329468133) := rfl
  have hBridge7 : q11EdgeS004G033082F04LogH0 = N3.frac (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308) (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865) := rfl
  have hBridge8 : q11EdgeS004G033082F04LogP6 = N3.frac (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361) (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1395817840357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395817840356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2495329468133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495329468132 rfl
  have hInt15 : (0 : Int) * 2495329468133 ≤ (296306212581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296306212581 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296306212581 : Int) * (3620707811851481595331331410266425018459562030846094423903682664550748262888959190233444356808465141638459181483479755420539308 : Int) * (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) = (1072838218592152456786054501980165857366575836264038933662803323471138527646192415019144582604323886958653560873935211349248207249914633948 : Int) * 2495329468133 * 3603625762020097026399482761218525879771945025462433499400118562024829279334718795161366564279636278550799980938453887317367865 := rfl
  have hBridge21 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0) = N3.frac (1072838218592152456786054501980165857366575836264038933662803323471138527646192415019144582604323886958653560873935211349248207249914633948) (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1072838218592152456786054501980165857366575836264038933662803323471138527646192415019144582604323886958653560873935211349248207249914633948 : Int) * (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) = (2145676437184304913572109003960331714733151672528077867325606646942277055292384830038289165208647773917307121747870422698496414499829267896 : Int) * 1 * 8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) = N3.frac (2145676437184304913572109003960331714733151672528077867325606646942277055292384830038289165208647773917307121747870422698496414499829267896) (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145432891724867122703727163968101986781428622147977193491695731046008156371015347355310018198494938610569168888995300052649207485093803098588333722343551997537013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296306212581 : Int) * (458024899273630798085709323593743160559321898949068137513998360519574103420350342009399627889580081047590079824567704964380633122700913361 : Int) * (145432891724867122703727163968101986781428622147977193491695731046008156371015347355310018198494938610569168888995300052649207485093803098588333722343551997537013 : Int) = (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 2495329468133 * 58282039939872024703602860943941213567989027068001848680789708516143378120988181295031534523703121883268944619589019504274883147825369102693400177361 := rfl
  have hBridge31 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) = N3.frac (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741) (145432891724867122703727163968101986781428622147977193491695731046008156371015347355310018198494938610569168888995300052649207485093803098588333722343551997537013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2495329468133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (296306212581 : Int) * (296306212581 : Int) * (6226669154532920662505689 : Int) = (87797371614096762681561 : Int) * 2495329468133 * 2495329468133 := rfl
  have hBridge36 : (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) = N3.frac (87797371614096762681561) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082F04LogY ^ 2) = (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogY) := pow_two q11EdgeS004G033082F04LogY
  have hBridge38 : (q11EdgeS004G033082F04LogY ^ 2) = N3.frac (87797371614096762681561) (6226669154532920662505689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6226669154532920662505689 - (87797371614096762681561 : Int) * 1) * (6226669154532920662505689 : Int) = (6138871782918823899824128 : Int) * 1 * 6226669154532920662505689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2)) = N3.frac (6138871782918823899824128) (6226669154532920662505689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (145432891724867122703727163968101986781428622147977193491695731046008156371015347355310018198494938610569168888995300052649207485093803098588333722343551997537013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6226669154532920662505689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (143382256734828268467224768648404090270665347510227862490289486301268898277002990398251398664308949204252771101069663922952144087666988851619178224713609066315776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6138871782918823899824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 6226669154532920662505689 * (143382256734828268467224768648404090270665347510227862490289486301268898277002990398251398664308949204252771101069663922952144087666988851619178224713609066315776 : Int) = (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 145432891724867122703727163968101986781428622147977193491695731046008156371015347355310018198494938610569168888995300052649207485093803098588333722343551997537013 * (6138871782918823899824128 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))) = N3.frac (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741) (143382256734828268467224768648404090270665347510227862490289486301268898277002990398251398664308949204252771101069663922952144087666988851619178224713609066315776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143382256734828268467224768648404090270665347510227862490289486301268898277002990398251398664308949204252771101069663922952144087666988851619178224713609066315776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * (71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 : Int) = (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 1 * 143382256734828268467224768648404090270665347510227862490289486301268898277002990398251398664308949204252771101069663922952144087666988851619178224713609066315776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2)))) = N3.frac (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741) (71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G033082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G033082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G033082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((697908920179 : Int) * 1099511627776 - (1395817840357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1395817840357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1395817840357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1395817840357 : Int) = (1 : Int) * 1099511627776 * (1395817840357 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) / q11EdgeS004G033082F04LogDown) = N3.frac (1) (1395817840357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2145676437184304913572109003960331714733151672528077867325606646942277055292384830038289165208647773917307121747870422698496414499829267896 : Int) * 71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 - (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045) * (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) = (6586016267700011364572044249376670574952053538316037100028348176919520310499777604878709596770210538453137778632003163534445836315971357704440374385594248958322059 : Int) * 8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 * 71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) = N3.frac (6586016267700011364572044249376670574952053538316037100028348176919520310499777604878709596770210538453137778632003163534445836315971357704440374385594248958322059) (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6586016267700011364572044249376670574952053538316037100028348176919520310499777604878709596770210538453137778632003163534445836315971357704440374385594248958322059 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) * (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Int) = (1950151166979615953298173953186658596950674446393884887842186308961956607232176779937663072831720533825660507673469306040987207500615970342470913428192999510193355153696432631071 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogK : Rat) * L2.lo)) = N3.frac (1950151166979615953298173953186658596950674446393884887842186308961956607232176779937663072831720533825660507673469306040987207500615970342470913428192999510193355153696432631071) (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2145676437184304913572109003960331714733151672528077867325606646942277055292384830038289165208647773917307121747870422698496414499829267896 : Int) * 71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 + (135715623171563559745292874694941379814205249451211184046076539075398401899652807640933220841632211889710435370245117573603056911054386691227329194741 : Int) * 8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045) * (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) = (6586016267804512394414148190380546088467158400772975142105780788634999245587834374341442258653729118501194581787080198769534576847645711525952252137839292438272629 : Int) * 8992233556091985544542476178537726422557623483722089326429979825934558017142429539211131402753354351238859152456818676846993868743955746045 * 71691128367414134233612384324202045135332673755113931245144743150634449138501495199125699332154474602126385550534831961476072043833494425809589112356804533157888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) = N3.frac (6586016267804512394414148190380546088467158400772975142105780788634999245587834374341442258653729118501194581787080198769534576847645711525952252137839292438272629) (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1395817840357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6586016267804512394414148190380546088467158400772975142105780788634999245587834374341442258653729118501194581787080198769534576847645711525952252137839292438272629 : Int) * 1395817840357 + (1 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) * (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) = (6586016267824286525123349526435081607939633839921560137709271585184020650662434668393201025883115951916354523569029739707340561753506745029782169079629785286564469 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 * 1395817840357 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) / q11EdgeS004G033082F04LogDown)) = N3.frac (6586016267824286525123349526435081607939633839921560137709271585184020650662434668393201025883115951916354523569029739707340561753506745029782169079629785286564469) (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6586016267824286525123349526435081607939633839921560137709271585184020650662434668393201025883115951916354523569029739707340561753506745029782169079629785286564469 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880) * (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Int) = (1950151166981986313876507058258025541099449244623667220731103064738230232754972661096100091106114012061315981690639715048669779247867765898561902224015429416998887018650176541409 : Int) * 27601084421454441679940767964817787377103079395718863529380726112994262918323075651663394242879472721818658436955910305168287736875895353936691808257369745265786880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) / q11EdgeS004G033082F04LogDown)) + ((q11EdgeS004G033082F04LogK : Rat) * L2.hi)) = N3.frac (1950151166981986313876507058258025541099449244623667220731103064738230232754972661096100091106114012061315981690639715048669779247867765898561902224015429416998887018650176541409) (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4072976234037 : Int) * 526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 ≤ (1950151166979615953298173953186658596950674446393884887842186308961956607232176779937663072831720533825660507673469306040987207500615970342470913428192999510193355153696432631071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267872475379499102170964529137424522503110392107753874053240774021565095837900747638556320816190610562855418978748927072513364508472682296787915178268555888443305553197684228096 rfl
  have hInt114 : (1950151166979615953298173953186658596950674446393884887842186308961956607232176779937663072831720533825660507673469306040987207500615970342470913428192999510193355153696432631071 : Int) * 1099511627776 < ((4072976234037 : Int)+1) * 526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258576430974536116638940865699340526040878396415326256130565189742516151841296099355145504189902848028961644104058810376527768168145805136391783923320069929156694446802315771903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogK : Rat) * L2.lo))) = N3.frac (4072976234037) 1099511627776 := root129_rdn_cert (4072976234037 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4072976234043 : Int)-1) * 526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 < (1950151166981986313876507058258025541099449244623667220731103064738230232754972661096100091106114012061315981690639715048669779247867765898561902224015429416998887018650176541409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241866961508416121888546965371856397457102566351915956065875433347517144543251031524279069789702076547680285181467591154037887541746447590987435153739747917171279354379458576383 rfl
  have hInt118 : (1950151166981986313876507058258025541099449244623667220731103064738230232754972661096100091106114012061315981690639715048669779247867765898561902224015429416998887018650176541409 : Int) * 1099511627776 ≤ (4072976234043 : Int) * 526448906354035218809905394836765048543988788523080130183805963764081247679196846993701825006093458591817063082807737449041132676618487433179699101588625817600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284581944845619096921358429464908651086886222171164174117930530416564103135945815469422755216391382044136777901340146295003245134872039842192263947848877900428720645620541423616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) / q11EdgeS004G033082F04LogDown)) + ((q11EdgeS004G033082F04LogK : Rat) * L2.hi))) = N3.frac (4072976234043) 1099511627776 := root129_rup_cert (4072976234043 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082F04LogPositive.lo = N3.frac (4072976234037) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G033082F04LogPositive.hi = N3.frac (4072976234043) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4072976234037 : Int) * 1099511627776 = (4072976234037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogK : Rat) * L2.lo))) = q11EdgeS004G033082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4072976234043 : Int) * 1099511627776 = (4072976234043 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082F04LogY * q11EdgeS004G033082F04LogP6) / ((1 : Rat) - (q11EdgeS004G033082F04LogY ^ 2))))) + ((q11EdgeS004G033082F04LogUp - q11EdgeS004G033082F04LogDown) / q11EdgeS004G033082F04LogDown)) + ((q11EdgeS004G033082F04LogK : Rat) * L2.hi))) = q11EdgeS004G033082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082F04LogValue : QI := ⟨((4072976234037 : Rat) / 1099511627776), ((4072976234043 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F04LogValue_exact : logI q11EdgeS004G033082F04LogArgument = q11EdgeS004G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082F04LogArgument q11EdgeS004G033082F04LogK q11EdgeS004G033082F04LogPositive q11EdgeS004G033082F04LogValue q11EdgeS004G033082F04LogK_exact q11EdgeS004G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04LogArgument = N3.frac (6827048346161100407885813616159847391735561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (6827048346161100407885813616159847391735561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6827048346161100407885813616159847391735560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F04LogPositive.lo = N3.frac (4072976234037) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082F04LogPositive.hi = N3.frac (4072976234043) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082F04LogValue.lo = N3.frac (4072976234037) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082F04LogValue.hi = N3.frac (4072976234043) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4072976234037 : Int) * 1099511627776 = (4072976234037 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082F04LogPositive.lo = q11EdgeS004G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4072976234043 : Int) * 1099511627776 = (4072976234043 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082F04LogPositive.hi = q11EdgeS004G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082F04AtanMagnitude : Rat := ((2582122202528755379581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082F04AtanReduced : Rat := ((399616412787500000000 : Rat) / 2582122202528755379581)
def q11EdgeS004G033082F04AtanRatio : Rat := ((-983656551378755379581 : Rat) / 10728105222902521518324)
def q11EdgeS004G033082F04AtanDown : Rat := ((-100813870997 : Rat) / 1099511627776)
def q11EdgeS004G033082F04AtanUp : Rat := ((-25203467749 : Rat) / 274877906944)
def q11EdgeS004G033082F04AtanIndex : Nat := 1
theorem q11EdgeS004G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082F04AtanArgument = q11EdgeS004G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082F04AtanArgument = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (2582122202528755379581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2582122202528755379581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082F04AtanMagnitude = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2582122202528755379581 : Int) * 399616412787500000000 = (2582122202528755379581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082F04AtanArgument = q11EdgeS004G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082F04AtanMagnitude = q11EdgeS004G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G033082F04AtanMagnitude = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (2582122202528755379581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182505789741255379580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (2582122202528755379581 : Int) = (399616412787500000000 : Int) * 1 * (2582122202528755379581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082F04AtanMagnitude) = N3.frac (399616412787500000000) (2582122202528755379581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082F04AtanReduced = N3.frac (399616412787500000000) (2582122202528755379581) := rfl
  have hInt14 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 2582122202528755379581 = (399616412787500000000 : Int) * 2582122202528755379581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082F04AtanMagnitude) = q11EdgeS004G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082F04AtanIndex_exact : atIdx q11EdgeS004G033082F04AtanReduced = q11EdgeS004G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G033082F04AtanReduced = N3.frac (399616412787500000000) (2582122202528755379581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2582122202528755379581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582122202528755379580 rfl
  have hInt12 : (1 : Int) * 2582122202528755379581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614809099771244620419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2582122202528755379581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2582122202528755379580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (399616412787500000000 : Int) * 8 < (3 : Int) * 2582122202528755379581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4549435305286266138742 rfl
  have hBridge25 : q11EdgeS004G033082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G033082F04AtanIndex]
theorem q11EdgeS004G033082F04AtanRatio_exact : (q11EdgeS004G033082F04AtanReduced - (q11EdgeS004G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082F04AtanReduced * ((q11EdgeS004G033082F04AtanIndex : Rat) / 4)) = q11EdgeS004G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G033082F04AtanReduced = N3.frac (399616412787500000000) (2582122202528755379581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G033082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G033082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10328488810115021518324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (1 : Int) * 2582122202528755379581) * (10328488810115021518324 : Int) = (-983656551378755379581 : Int) * 2582122202528755379581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082F04AtanReduced - ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-983656551378755379581) (10328488810115021518324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (2582122202528755379581 : Int) = (99904103196875000000 : Int) * 2582122202528755379581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082F04AtanReduced * ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (99904103196875000000) (2582122202528755379581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2582122202528755379581 + (99904103196875000000 : Int) * 1) * (2582122202528755379581 : Int) = (2682026305725630379581 : Int) * 1 * 2582122202528755379581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082F04AtanReduced * ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2682026305725630379581) (2582122202528755379581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10328488810115021518324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2582122202528755379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10728105222902521518324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2682026305725630379581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-983656551378755379581 : Int) * 2582122202528755379581 * (10728105222902521518324 : Int) = (-983656551378755379581 : Int) * 10328488810115021518324 * (2682026305725630379581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F04AtanReduced - ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F04AtanReduced * ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-983656551378755379581) (10728105222902521518324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082F04AtanRatio = N3.frac (-983656551378755379581) (10728105222902521518324) := rfl
  have hInt35 : (10728105222902521518324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10728105222902521518324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-983656551378755379581 : Int) * 10728105222902521518324 = (-983656551378755379581 : Int) * 10728105222902521518324 := rfl
  have hBridge38 : ((q11EdgeS004G033082F04AtanReduced - ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F04AtanReduced * ((q11EdgeS004G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082F04AtanDown_exact : rdn q11EdgeS004G033082F04AtanRatio = q11EdgeS004G033082F04AtanDown := by
  have hBridge1 : q11EdgeS004G033082F04AtanRatio = N3.frac (-983656551378755379581) (10728105222902521518324) := rfl
  have hInt2 : 0 < (10728105222902521518324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-100813870997 : Int) * 10728105222902521518324 ≤ (-983656551378755379581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4954829746310244807172 rfl
  have hInt4 : (-983656551378755379581 : Int) * 1099511627776 < ((-100813870997 : Int)+1) * 10728105222902521518324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5773275476592276711151 rfl
  have hBridge5 : (rdn q11EdgeS004G033082F04AtanRatio) = N3.frac (-100813870997) 1099511627776 := root129_rdn_cert (-100813870997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100813870997 : Int) * 1099511627776 = (-100813870997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082F04AtanRatio) = q11EdgeS004G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082F04AtanUp_exact : rup q11EdgeS004G033082F04AtanRatio = q11EdgeS004G033082F04AtanUp := by
  have hBridge1 : q11EdgeS004G033082F04AtanRatio = N3.frac (-983656551378755379581) (10728105222902521518324) := rfl
  have hInt2 : 0 < (10728105222902521518324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-100813870996 : Int)-1) * 10728105222902521518324 < (-983656551378755379581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4954829746310244807171 rfl
  have hInt4 : (-983656551378755379581 : Int) * 1099511627776 ≤ (-100813870996 : Int) * 10728105222902521518324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5773275476592276711152 rfl
  have hBridge5 : (rup q11EdgeS004G033082F04AtanRatio) = N3.frac (-100813870996) 1099511627776 := root129_rup_cert (-100813870996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F04AtanUp = N3.frac (-25203467749) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100813870996 : Int) * 274877906944 = (-25203467749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082F04AtanRatio) = q11EdgeS004G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082F04AtanH0 : Rat := ((1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G033082F04AtanH1 : Rat := ((350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G033082F04AtanH2 : Rat := ((173874298921014448021671064621020346326410298000292818041777519990795003659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G033082F04AtanH3 : Rat := ((143749082959066452077045320964433658109974812847759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082F04AtanH4 : Rat := ((13206713086492323101801855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F04AtanP1 : Rat := ((10163436585399757774009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082F04AtanP2 : Rat := ((103295443225442287796162271716410630715932081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082F04AtanP3 : Rat := ((1049836686782543707042690503083168725175529787860968115712191082729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082F04AtanP4 : Rat := ((10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082F04AtanP5 : Rat := ((108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082F04AtanP6 : Rat := ((1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082F04AtanH6_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 6 0 = q11EdgeS004G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082F04AtanH5_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 5 1 = q11EdgeS004G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10163436585399757774009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH6)) = q11EdgeS004G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 5 0 q11EdgeS004G033082F04AtanH6 q11EdgeS004G033082F04AtanH5 q11EdgeS004G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da15a1fddd62f639 : q11EdgeS004G033082F04AtanH4 = N3.frac (13206713086492323101801855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanH4_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 4 2 = q11EdgeS004G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH4 = N3.frac (13206713086492323101801855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da15a1fddd62f639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10163436585399757774009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10163436585399757774009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH5) = N3.frac (-10163436585399757774009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10163436585399757774009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206713086492323101801855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH5)) = N3.frac (13206713086492323101801855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206713086492323101801855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206713086492323101801855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH5)) = q11EdgeS004G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 4 1 q11EdgeS004G033082F04AtanH5 q11EdgeS004G033082F04AtanH4 q11EdgeS004G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_beda3cb00bfd6c40 : q11EdgeS004G033082F04AtanH3 = N3.frac (143749082959066452077045320964433658109974812847759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanH3_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 3 3 = q11EdgeS004G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH3 = N3.frac (143749082959066452077045320964433658109974812847759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_beda3cb00bfd6c40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH4 = N3.frac (13206713086492323101801855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da15a1fddd62f639
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10163436585399757774009 : Int) * (13206713086492323101801855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-134225590956133832159925353496908690851786986695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH4) = N3.frac (-134225590956133832159925353496908690851786986695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-134225590956133832159925353496908690851786986695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143749082959066452077045320964433658109974812847759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH4)) = N3.frac (143749082959066452077045320964433658109974812847759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143749082959066452077045320964433658109974812847759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143749082959066452077045320964433658109974812847759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH4)) = q11EdgeS004G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 3 2 q11EdgeS004G033082F04AtanH4 q11EdgeS004G033082F04AtanH3 q11EdgeS004G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d085330d79c7754c : q11EdgeS004G033082F04AtanH2 = N3.frac (173874298921014448021671064621020346326410298000292818041777519990795003659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanH2_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 2 4 = q11EdgeS004G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH2 = N3.frac (173874298921014448021671064621020346326410298000292818041777519990795003659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d085330d79c7754c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH3 = N3.frac (143749082959066452077045320964433658109974812847759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_beda3cb00bfd6c40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10163436585399757774009 : Int) * (143749082959066452077045320964433658109974812847759 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-208712098409120121415077590505717348102121558078691762452298787434870833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH3) = N3.frac (-208712098409120121415077590505717348102121558078691762452298787434870833) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-208712098409120121415077590505717348102121558078691762452298787434870833 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173874298921014448021671064621020346326410298000292818041777519990795003659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH3)) = N3.frac (173874298921014448021671064621020346326410298000292818041777519990795003659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173874298921014448021671064621020346326410298000292818041777519990795003659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173874298921014448021671064621020346326410298000292818041777519990795003659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH3)) = q11EdgeS004G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 2 3 q11EdgeS004G033082F04AtanH3 q11EdgeS004G033082F04AtanH2 q11EdgeS004G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe8ea6c6691e4598 : q11EdgeS004G033082F04AtanH1 = N3.frac (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanH1_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 1 5 = q11EdgeS004G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH1 = N3.frac (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe8ea6c6691e4598
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH2 = N3.frac (173874298921014448021671064621020346326410298000292818041777519990795003659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d085330d79c7754c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10163436585399757774009 : Int) * (173874298921014448021671064621020346326410298000292818041777519990795003659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1767160410914571869031072777258448406468513061254672408854761106075585459180226173347960850098931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH2) = N3.frac (-1767160410914571869031072777258448406468513061254672408854761106075585459180226173347960850098931) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1767160410914571869031072777258448406468513061254672408854761106075585459180226173347960850098931 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH2)) = N3.frac (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH2)) = q11EdgeS004G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 1 4 q11EdgeS004G033082F04AtanH2 q11EdgeS004G033082F04AtanH1 q11EdgeS004G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6764dcf0c9e6c04 : q11EdgeS004G033082F04AtanH0 = N3.frac (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanH0_exact : hsum (-q11EdgeS004G033082F04AtanDown ^ 2) 0 6 = q11EdgeS004G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge8 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (-10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F04AtanH0 = N3.frac (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6764dcf0c9e6c04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F04AtanH1 = N3.frac (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe8ea6c6691e4598
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10163436585399757774009 : Int) * (350670700516035591726147508740717650502977733127593034632407104184590669294625464580440783494436109 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3564019427052437850760117967199878914292577703015592338995357838384279711100942305585524476301460574885423452370511290981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH1) = N3.frac (-3564019427052437850760117967199878914292577703015592338995357838384279711100942305585524476301460574885423452370511290981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3564019427052437850760117967199878914292577703015592338995357838384279711100942305585524476301460574885423452370511290981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH1)) = N3.frac (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F04AtanDown ^ 2)) * q11EdgeS004G033082F04AtanH1)) = q11EdgeS004G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F04AtanDown ^ 2) 0 5 q11EdgeS004G033082F04AtanH1 q11EdgeS004G033082F04AtanH0 q11EdgeS004G033082F04AtanH1_exact hBridge33
theorem q11EdgeS004G033082F04AtanP0_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a7ad6baefa74f93 : q11EdgeS004G033082F04AtanP1 = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP1_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP1 = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a7ad6baefa74f93
  have hBridge2 : q11EdgeS004G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP0 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10163436585399757774009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10163436585399757774009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP0 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 0 q11EdgeS004G033082F04AtanP0 q11EdgeS004G033082F04AtanP1 q11EdgeS004G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c306f25ff3827a4 : q11EdgeS004G033082F04AtanP2 = N3.frac (103295443225442287796162271716410630715932081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP2_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP2 = N3.frac (103295443225442287796162271716410630715932081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c306f25ff3827a4
  have hBridge2 : q11EdgeS004G033082F04AtanP1 = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a7ad6baefa74f93
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10163436585399757774009 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (103295443225442287796162271716410630715932081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP1 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (103295443225442287796162271716410630715932081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103295443225442287796162271716410630715932081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (103295443225442287796162271716410630715932081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP1 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 1 q11EdgeS004G033082F04AtanP1 q11EdgeS004G033082F04AtanP2 q11EdgeS004G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3877527c929f6e15 : q11EdgeS004G033082F04AtanP3 = N3.frac (1049836686782543707042690503083168725175529787860968115712191082729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP3_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP3 = N3.frac (1049836686782543707042690503083168725175529787860968115712191082729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3877527c929f6e15
  have hBridge2 : q11EdgeS004G033082F04AtanP2 = N3.frac (103295443225442287796162271716410630715932081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c306f25ff3827a4
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103295443225442287796162271716410630715932081 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1049836686782543707042690503083168725175529787860968115712191082729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP2 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (1049836686782543707042690503083168725175529787860968115712191082729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1049836686782543707042690503083168725175529787860968115712191082729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1049836686782543707042690503083168725175529787860968115712191082729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP2 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 2 q11EdgeS004G033082F04AtanP2 q11EdgeS004G033082F04AtanP3 q11EdgeS004G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b09073626280812 : q11EdgeS004G033082F04AtanP4 = N3.frac (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP4_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP4 = N3.frac (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b09073626280812
  have hBridge2 : q11EdgeS004G033082F04AtanP3 = N3.frac (1049836686782543707042690503083168725175529787860968115712191082729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3877527c929f6e15
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1049836686782543707042690503083168725175529787860968115712191082729 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP3 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP3 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 3 q11EdgeS004G033082F04AtanP3 q11EdgeS004G033082F04AtanP4 q11EdgeS004G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e68c17273aa4ce8 : q11EdgeS004G033082F04AtanP5 = N3.frac (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP5_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP5 = N3.frac (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e68c17273aa4ce8
  have hBridge2 : q11EdgeS004G033082F04AtanP4 = N3.frac (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b09073626280812
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10669948591140571028500376240433669291023641873673788306540368784231508885400804604990561 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP4 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP4 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 4 q11EdgeS004G033082F04AtanP4 q11EdgeS004G033082F04AtanP5 q11EdgeS004G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_501b90fab6803e43 : q11EdgeS004G033082F04AtanP6 = N3.frac (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanP6_exact : (q11EdgeS004G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G033082F04AtanP6 = N3.frac (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_501b90fab6803e43
  have hBridge2 : q11EdgeS004G033082F04AtanP5 = N3.frac (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e68c17273aa4ce8
  have hBridge3 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-100813870997 : Int) * (-100813870997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163436585399757774009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F04AtanDown ^ 2) = (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanDown) := pow_two q11EdgeS004G033082F04AtanDown
  have hBridge10 : (q11EdgeS004G033082F04AtanDown ^ 2) = N3.frac (10163436585399757774009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108443345875532681366436621901050776841475449735429800710649814473483360076717447522544671573742768197816129049 : Int) * (10163436585399757774009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F04AtanP5 * (q11EdgeS004G033082F04AtanDown ^ 2)) = N3.frac (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F04AtanP5 * (q11EdgeS004G033082F04AtanDown ^ 2)) = q11EdgeS004G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F04AtanDown ^ 2) 5 q11EdgeS004G033082F04AtanP5 q11EdgeS004G033082F04AtanP6 q11EdgeS004G033082F04AtanP5_exact hBridge19
def q11EdgeS004G033082F04AtanSeries : QI := ⟨((-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019 : Rat) / (6435 * 2 ^ 520)), ((-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G033082F04AtanShifted : QI := ⟨((323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557 : Rat) / (613689422607421875 * 2 ^ 520)), ((323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G033082F04AtanPositive : QI := ⟨((2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G033082F04AtanValue : QI := ⟨((779142355535 : Rat) / 549755813888), ((48696397221 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_81afbd0fc456e1e9 : q11EdgeS004G033082F04AtanSeries.lo = N3.frac (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_964aa9291ebe2d23 : q11EdgeS004G033082F04AtanSeries.hi = N3.frac (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanSeries_exact : atser q11EdgeS004G033082F04AtanRatio = q11EdgeS004G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082F04AtanRatio q11EdgeS004G033082F04AtanDown q11EdgeS004G033082F04AtanUp q11EdgeS004G033082F04AtanH0 q11EdgeS004G033082F04AtanP6 q11EdgeS004G033082F04AtanSeries
    q11EdgeS004G033082F04AtanDown_exact q11EdgeS004G033082F04AtanUp_exact q11EdgeS004G033082F04AtanH0_exact q11EdgeS004G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04AtanDown = N3.frac (-100813870997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F04AtanUp = N3.frac (-25203467749) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G033082F04AtanH0 = N3.frac (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6764dcf0c9e6c04
  have hBridge7 : q11EdgeS004G033082F04AtanP6 = N3.frac (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_501b90fab6803e43
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-100813870997 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100813870996 rfl
  have hBridge11 : q11EdgeS004G033082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-100813870997 : Int) * (1274649670225967314028919872174290998878911789747450046512181023649236293187235449036088925397366765985886646674139497930139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-128502367420529260636050116320628702660916884795341816198780667507285513838948424526189636922430490109596263920471618440311381664278583 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) = N3.frac (-128502367420529260636050116320628702660916884795341816198780667507285513838948424526189636922430490109596263920471618440311381664278583) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082F04AtanDown) = N3.frac (100813870997) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-100813870997) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (100813870997 : Int) * (1102157068914548780716080769993129491708863967628624240895334908656235150326267051239018513658651505432442350987208509988705322087441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) = N3.frac (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat)) = N3.frac (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-128502367420529260636050116320628702660916884795341816198780667507285513838948424526189636922430490109596263920471618440311381664278583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) - (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat))) = N3.frac (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-128502367420529260636050116320628702660916884795341816198780667507285513838948424526189636922430490109596263920471618440311381664278583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (111112720563982959595574608029519785153453593113933708226209345260380469064689188964182001448877975361646087871063834323141924267970611727848677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2019547788131631251427144422809133657123137355914227465692134251770353684424823091654001222612632453464976640227885648003496448852925781418790628980537165076789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) + (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat))) = N3.frac (-2019547788131631251427144422809133657123137355914227465692134251770353684424823091654001222612632453464976640227885648003496448852925781418790628980537165076789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25203467749 : Int) * 1099511627776 - (-100813870997 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G033082F04AtanUp - q11EdgeS004G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2019547788131631251427144422809133657123137355914227465692134251770353684424823091654001222612632453464976640227885648003496448852925781418790628980537165076789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) + (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F04AtanUp - q11EdgeS004G033082F04AtanDown)) = N3.frac (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082F04AtanSeries.lo = N3.frac (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81afbd0fc456e1e9
  have hBridge53 : q11EdgeS004G033082F04AtanSeries.hi = N3.frac (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964aa9291ebe2d23
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) - (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat))) = q11EdgeS004G033082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082F04AtanDown * q11EdgeS004G033082F04AtanH0) + (((-q11EdgeS004G033082F04AtanDown) * q11EdgeS004G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F04AtanUp - q11EdgeS004G033082F04AtanDown)) = q11EdgeS004G033082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_938d2dd4f3328109 : q11EdgeS004G033082F04AtanShifted.lo = N3.frac (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62897f3819c83f5f : q11EdgeS004G033082F04AtanShifted.hi = N3.frac (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanShifted_exact : atanS q11EdgeS004G033082F04AtanReduced = q11EdgeS004G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082F04AtanReduced q11EdgeS004G033082F04AtanRatio q11EdgeS004G033082F04AtanIndex q11EdgeS004G033082F04AtanSeries q11EdgeS004G033082F04AtanShifted
    q11EdgeS004G033082F04AtanIndex_exact q11EdgeS004G033082F04AtanRatio_exact q11EdgeS004G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082F04AtanSeries.lo = N3.frac (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81afbd0fc456e1e9
  have hBridge9 : q11EdgeS004G033082F04AtanSeries.hi = N3.frac (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964aa9291ebe2d23
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2019547788131741253020502765939133275985086580501529384749317046141497631676630868318375264909706993646411029423493677630488802048905691923815919886147735267019 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G033082F04AtanSeries.lo) = N3.frac (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2019547788111542799505861012800193078949418330736735236644085162414575009389633824514696030847158283691763069393472161701730197234593573695294408864591187794229 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G033082F04AtanSeries.hi) = N3.frac (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082F04AtanShifted.lo = N3.frac (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938d2dd4f3328109
  have hBridge21 : q11EdgeS004G033082F04AtanShifted.hi = N3.frac (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62897f3819c83f5f
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G033082F04AtanSeries.lo) = q11EdgeS004G033082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G033082F04AtanSeries.hi) = q11EdgeS004G033082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_96c379c7eab840b3 : q11EdgeS004G033082F04AtanPositive.lo = N3.frac (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2b5ef978a61a07b : q11EdgeS004G033082F04AtanPositive.hi = N3.frac (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F04AtanPositive_exact : atanP q11EdgeS004G033082F04AtanMagnitude = q11EdgeS004G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082F04AtanMagnitude q11EdgeS004G033082F04AtanReduced q11EdgeS004G033082F04AtanShifted q11EdgeS004G033082F04AtanPositive
    q11EdgeS004G033082F04AtanReduced_exact q11EdgeS004G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04AtanMagnitude = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (2582122202528755379581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182505789741255379580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082F04AtanShifted.lo = N3.frac (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938d2dd4f3328109
  have hBridge24 : q11EdgeS004G033082F04AtanShifted.hi = N3.frac (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62897f3819c83f5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (323430549574082730749508763475346465375675683138479011479876394801160494587905994734551322883141979881058384789433736875480983755752130123184103161850069715235766530834112219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F04AtanShifted.hi) = N3.frac (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (323430549572156456110491970597969845030409647924352146716772842947661578667986941069052760599844190626864446408460113982143971791133800355004172378164888662481944788580491557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F04AtanShifted.lo) = N3.frac (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082F04AtanPositive.lo = N3.frac (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96c379c7eab840b3
  have hBridge46 : q11EdgeS004G033082F04AtanPositive.hi = N3.frac (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b5ef978a61a07b
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F04AtanShifted.hi) = q11EdgeS004G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F04AtanShifted.lo) = q11EdgeS004G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082F04AtanValue_exact : atanI q11EdgeS004G033082F04AtanArgument = q11EdgeS004G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082F04AtanArgument q11EdgeS004G033082F04AtanMagnitude q11EdgeS004G033082F04AtanPositive q11EdgeS004G033082F04AtanValue
    q11EdgeS004G033082F04AtanMagnitude_exact q11EdgeS004G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04AtanArgument = N3.frac (2582122202528755379581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (2582122202528755379581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2582122202528755379581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F04AtanPositive.lo = N3.frac (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96c379c7eab840b3
  have hBridge10 : q11EdgeS004G033082F04AtanPositive.hi = N3.frac (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b5ef978a61a07b
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1558284711070 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1549937625475955950371537896567978429413663742099396625699824887286887263881543322824610104104164638373153851330020064659445678486639131306919992746301091210422456737842855936 rfl
  have hInt13 : (2985337018777416830675201040505424742757100433137510496789806794723499098867051384209535241073984784617038304638830990897408904167066740649259292835094922305262079145186746661 : Int) * 1099511627776 < ((1558284711070 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 556489230705211342981949673340581625037745414529315566332673108082974834104864753242774200307554686753441729906064841034985626100638119122896914757462364789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G033082F04AtanPositive.lo) = N3.frac (1558284711070) 1099511627776 := root129_rdn_cert (1558284711070 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1558284711072 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1561472144763973500975648416442762007796337676452687740264275229679929167707828806102107098114634263334523471570788432701184639924372382528650175884673424516188161206206332927 rfl
  have hInt17 : (2985337018779343105324749967663707199569133906201180161825167392360141575747132927851883113847214614251569164541863210416378894037865494945911380141716489610164985424959184603 : Int) * 1099511627776 ≤ (1558284711072 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 544954711417193792377839153465798046655071480176024451768222765689932930278579269965277206297085061792072109665296472993246664662904867901166731619090031483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G033082F04AtanPositive.hi) = N3.frac (1558284711072) 1099511627776 := root129_rup_cert (1558284711072 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082F04AtanValue.lo = N3.frac (779142355535) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G033082F04AtanValue.hi = N3.frac (48696397221) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1558284711070 : Int) * 549755813888 = (779142355535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082F04AtanPositive.lo) = q11EdgeS004G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1558284711072 : Int) * 34359738368 = (48696397221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082F04AtanPositive.hi) = q11EdgeS004G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082F04 : EV := ⟨⟨((7420736455481 : Rat) / 1099511627776), ((7420736455503 : Rat) / 1099511627776)⟩, ⟨((4072976234037 : Rat) / 2199023255552), ((4072976234043 : Rat) / 2199023255552)⟩, ⟨((779142355535 : Rat) / 549755813888), ((48696397221 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G033082F04AtU_exact : edge q11EdgeS004G033082F04U q11EdgeS004G033082Y = q11EdgeS004G033082F04 := by
  refine q11Edge082_exact q11EdgeS004G033082F04U q11EdgeS004G033082Y q11EdgeS004G033082F04LogArgument q11EdgeS004G033082F04AtanArgument q11EdgeS004G033082F04LogValue q11EdgeS004G033082F04AtanValue q11EdgeS004G033082F04
    q11EdgeS004G033082F04LogArgument_exact q11EdgeS004G033082F04AtanArgument_exact q11EdgeS004G033082F04LogValue_exact q11EdgeS004G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F04U = N3.frac (2582122202528755379581) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (2582122202528755379581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2582122202528755379581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082F04LogValue.lo = N3.frac (4072976234037) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082F04LogValue.hi = N3.frac (4072976234043) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4072976234037 : Int) * (2199023255552 : Int) = (4072976234037 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) = N3.frac (4072976234037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4072976234043 : Int) * (2199023255552 : Int) = (4072976234043 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) = N3.frac (4072976234043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082F04AtanValue.lo = N3.frac (779142355535) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G033082F04AtanValue.hi = N3.frac (48696397221) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4072976234037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1873952978485 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (1873952978485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2582122202528755379581 : Int) * (1873952978485 : Int) * (180296318442471301747245580288000 : Int) = (967755118448201908485156340262957 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (967755118448201908485156340262957) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (779142355535 : Int) * (1408564987831807044900356096 : Int) = (1945987957310622783773828125 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.lo) = N3.frac (1945987957310622783773828125) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((967755118448201908485156340262957 : Int) * 1408564987831807044900356096 + (1945987957310622783773828125 : Int) * 180296318442471301747245580288000) * (180296318442471301747245580288000 : Int) = (1216841576983961624808206340262957 : Int) * 180296318442471301747245580288000 * 1408564987831807044900356096 := rfl
  have hBridge57 : ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.lo)) = N3.frac (1216841576983961624808206340262957) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4072976234043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1873952978491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (1873952978491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2582122202528755379581 : Int) * (1873952978491 : Int) * (901481592212356508736227901440000 : Int) = (4838775592256502275640954233592271 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (4838775592256502275640954233592271) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (88035311739487940306272256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (48696397221 : Int) * (88035311739487940306272256 : Int) = (121624247332070024147109375 : Int) * 81989273186296169 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.hi) = N3.frac (121624247332070024147109375) (88035311739487940306272256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (88035311739487940306272256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4838775592256502275640954233592271 : Int) * 88035311739487940306272256 + (121624247332070024147109375 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (6084207884936899322907354233592271 : Int) * 901481592212356508736227901440000 * 88035311739487940306272256 := rfl
  have hBridge77 : ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.hi)) = N3.frac (6084207884936899322907354233592271) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180296318442471301747245580288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7420736455481 : Int) * 180296318442471301747245580288000 ≤ (1216841576983961624808206340262957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92324400069567364191455786565632 rfl
  have hInt80 : (1216841576983961624808206340262957 : Int) * 1099511627776 < ((7420736455481 : Int)+1) * 180296318442471301747245580288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87971918372903937555789793722367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.lo))) = N3.frac (7420736455481) 1099511627776 := root129_rdn_cert (7420736455481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7420736455503 : Int)-1) * 901481592212356508736227901440000 < (6084207884936899322907354233592271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322480450041963428941425379639295 rfl
  have hInt84 : (6084207884936899322907354233592271 : Int) * 1099511627776 ≤ (7420736455503 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579001142170393079794802521800704 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.hi))) = N3.frac (7420736455503) 1099511627776 := root129_rup_cert (7420736455503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082F04.g.lo = N3.frac (7420736455481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7420736455481 : Int) * 1099511627776 = (7420736455481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.lo))) = q11EdgeS004G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082F04.g.hi = N3.frac (7420736455503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7420736455503 : Int) * 1099511627776 = (7420736455503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F04AtanValue.hi))) = q11EdgeS004G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082F04.l.lo = N3.frac (4072976234037) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4072976234037 : Int) * 2199023255552 = (4072976234037 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.lo) = q11EdgeS004G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082F04.l.hi = N3.frac (4072976234043) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4072976234043 : Int) * 2199023255552 = (4072976234043 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F04LogValue.hi) = q11EdgeS004G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082F04.a.lo = N3.frac (779142355535) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (779142355535 : Int) * 549755813888 = (779142355535 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G033082F04AtanValue.lo = q11EdgeS004G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082F04.a.hi = N3.frac (48696397221) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (48696397221 : Int) * 34359738368 = (48696397221 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G033082F04AtanValue.hi = q11EdgeS004G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082F04_exact : edge (q11EdgeS004G033082X + frequencyEdge 4) q11EdgeS004G033082Y = q11EdgeS004G033082F04 := by
  rw [q11EdgeS004G033082F04U_exact]
  exact q11EdgeS004G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
