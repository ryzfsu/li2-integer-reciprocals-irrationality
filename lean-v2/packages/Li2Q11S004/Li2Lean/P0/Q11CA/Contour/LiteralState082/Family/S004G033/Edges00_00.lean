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
def q11EdgeS004G033082P00U : Rat := ((634876964354221365831 : Rat) / 409946365931480845000)
def q11EdgeS004G033082P00LogArgument : Rat := ((562762037236780860291066260179179134320561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082P00AtanArgument : Rat := ((634876964354221365831 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082P00U_exact : q11EdgeS004G033082X - pinnedEdge 0 = q11EdgeS004G033082P00U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (8 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (634876964354221365831 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 0) = N3.frac (634876964354221365831) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P00U = N3.frac (634876964354221365831) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (634876964354221365831 : Int) * 409946365931480845000 = (634876964354221365831 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 0) = q11EdgeS004G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P00LogArgument_exact : q11EdgeS004G033082P00U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P00LogArgument := by
  have hBridge1 : q11EdgeS004G033082P00U = N3.frac (634876964354221365831) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (634876964354221365831 : Int) * (634876964354221365831 : Int) * (168056022940427598817413414601914025000000 : Int) = (403068759867631266770910010179179134320561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082P00U * q11EdgeS004G033082P00U) = N3.frac (403068759867631266770910010179179134320561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00U ^ 2) = (q11EdgeS004G033082P00U * q11EdgeS004G033082P00U) := pow_two q11EdgeS004G033082P00U
  have hBridge8 : (q11EdgeS004G033082P00U ^ 2) = N3.frac (403068759867631266770910010179179134320561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((403068759867631266770910010179179134320561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P00U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P00LogArgument = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 = (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P00U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P00AtanArgument_exact : q11EdgeS004G033082P00U / q11EdgeS004G033082Y = q11EdgeS004G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P00U = N3.frac (634876964354221365831) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (634876964354221365831 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (634876964354221365831 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P00U / q11EdgeS004G033082Y) = N3.frac (634876964354221365831) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P00AtanArgument = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (634876964354221365831 : Int) * 399616412787500000000 = (634876964354221365831 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P00U / q11EdgeS004G033082Y) = q11EdgeS004G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P00LogK : Int := 2
def q11EdgeS004G033082P00LogDown : Rat := ((460235962379 : Rat) / 549755813888)
def q11EdgeS004G033082P00LogUp : Rat := ((920471924759 : Rat) / 1099511627776)
def q11EdgeS004G033082P00LogY : Rat := ((-89519851509 : Rat) / 1009991776267)
theorem q11EdgeS004G033082P00LogK_exact : logRed q11EdgeS004G033082P00LogArgument = q11EdgeS004G033082P00LogK := by
  have hBridge1 : q11EdgeS004G033082P00LogArgument = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (65291209122516878841874245827728641137041 : Int) * 562762037236780860291066260179179134320561 + (-218637887631466049420339981112416977980801 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P00LogArgument.num = (562762037236780860291066260179179134320561 : Int) ∧ q11EdgeS004G033082P00LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (65291209122516878841874245827728641137041) (-218637887631466049420339981112416977980801) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 562762037236780860291066260179179134320561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (562762037236780860291066260179179134320561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 562762037236780860291066260179179134320561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (672224091761710395269653658407656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (562762037236780860291066260179179134320561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P00LogArgument / pow2z (2 : Int)) = N3.frac (562762037236780860291066260179179134320561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (672224091761710395269653658407656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672224091761710395269653658407656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (562762037236780860291066260179179134320561 : Int) * 3 ≤ (4 : Int) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000610255336499000205415853093086997038317 rfl
  have hBridge42 : (q11EdgeS004G033082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (672224091761710395269653658407656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672224091761710395269653658407656099999999 rfl
  have hInt45 : (2 : Int) * 672224091761710395269653658407656100000000 ≤ (562762037236780860291066260179179134320561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343837928186921790333891463722225202961683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 562762037236780860291066260179179134320561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G033082P00LogDown_exact : rdn (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK) = q11EdgeS004G033082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogArgument = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672224091761710395269653658407656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562762037236780860291066260179179134320561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK) = N3.frac (562762037236780860291066260179179134320561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (672224091761710395269653658407656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (920471924758 : Int) * 672224091761710395269653658407656100000000 ≤ (562762037236780860291066260179179134320561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150870216796823497750519629954849095502336 rfl
  have hInt18 : (562762037236780860291066260179179134320561 : Int) * 1099511627776 < ((920471924758 : Int)+1) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521353874964886897519134028452807004497663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK)) = N3.frac (920471924758) 1099511627776 := root129_rdn_cert (920471924758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P00LogDown = N3.frac (460235962379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (920471924758 : Int) * 549755813888 = (460235962379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK)) = q11EdgeS004G033082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P00LogUp_exact : rup (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK) = q11EdgeS004G033082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogArgument = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672224091761710395269653658407656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562762037236780860291066260179179134320561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (562762037236780860291066260179179134320561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK) = N3.frac (562762037236780860291066260179179134320561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (672224091761710395269653658407656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((920471924759 : Int)-1) * 672224091761710395269653658407656100000000 < (562762037236780860291066260179179134320561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150870216796823497750519629954849095502335 rfl
  have hInt18 : (562762037236780860291066260179179134320561 : Int) * 1099511627776 ≤ (920471924759 : Int) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521353874964886897519134028452807004497664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK)) = N3.frac (920471924759) 1099511627776 := root129_rup_cert (920471924759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P00LogUp = N3.frac (920471924759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (920471924759 : Int) * 1099511627776 = (920471924759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P00LogArgument / pow2z q11EdgeS004G033082P00LogK)) = q11EdgeS004G033082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P00LogY_exact : logCoordinate q11EdgeS004G033082P00LogDown = q11EdgeS004G033082P00LogY := by
  have hBridge1 : q11EdgeS004G033082P00LogDown = N3.frac (460235962379) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((460235962379 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-89519851509 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P00LogDown - (1 : Rat)) = N3.frac (-89519851509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((460235962379 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1009991776267 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P00LogDown + (1 : Rat)) = N3.frac (1009991776267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-89519851509 : Int) * 549755813888 * (1009991776267 : Int) = (-89519851509 : Int) * 549755813888 * (1009991776267 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P00LogDown - (1 : Rat)) / (q11EdgeS004G033082P00LogDown + (1 : Rat))) = N3.frac (-89519851509) (1009991776267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P00LogDown = ((q11EdgeS004G033082P00LogDown - (1 : Rat)) / (q11EdgeS004G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P00LogDown = N3.frac (-89519851509) (1009991776267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt23 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89519851509 : Int) * 1009991776267 = (-89519851509 : Int) * 1009991776267 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P00LogDown = q11EdgeS004G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P00LogH0 : Rat := ((38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348 : Rat) / 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715)
def q11EdgeS004G033082P00LogH1 : Rat := ((38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579 : Rat) / 113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305)
def q11EdgeS004G033082P00LogH2 : Rat := ((7472229071904174740313246329298080513480568003347475733617525208417957408 : Rat) / 37151390230515115764608320711281031441975978546783090302896915683405589915)
def q11EdgeS004G033082P00LogH3 : Rat := ((1046969124121837857460078789102115648277246436085 : Rat) / 7283990831128186558723782410100205837277080514647)
def q11EdgeS004G033082P00LogH4 : Rat := ((1026640136702218937745628 : Rat) / 9180750493142728060097601)
def q11EdgeS004G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P00LogP1 : Rat := ((8013803814193409577081 : Rat) / 1020083388126969784455289)
def q11EdgeS004G033082P00LogP2 : Rat := ((64221051572380839408989096838374651280480561 : Rat) / 1040570118732598079817683201442886548182440073521)
def q11EdgeS004G033082P00LogP3 : Rat := ((514654908042257234340589598338142481201685299010248254413451622441 : Rat) / 1061468292300431878988809163179458041199313672765231151511340448097302569)
def q11EdgeS004G033082P00LogP4 : Rat := ((4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721 : Rat) / 1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441)
def q11EdgeS004G033082P00LogP5 : Rat := ((33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401 : Rat) / 1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449)
def q11EdgeS004G033082P00LogP6 : Rat := ((264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481 : Rat) / 1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761)
theorem q11EdgeS004G033082P00LogH6_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 6 0 = q11EdgeS004G033082P00LogH6 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P00LogH5_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 5 1 = q11EdgeS004G033082P00LogH5 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1020083388126969784455289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH6)) = q11EdgeS004G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 5 0 q11EdgeS004G033082P00LogH6 q11EdgeS004G033082P00LogH5 q11EdgeS004G033082P00LogH6_exact hBridge32
theorem q11EdgeS004G033082P00LogH4_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 4 2 = q11EdgeS004G033082P00LogH4 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH4 = N3.frac (1026640136702218937745628) (9180750493142728060097601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (1 : Int) * (1020083388126969784455289 : Int) = (728527619472128143371 : Int) * 1020083388126969784455289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH5) = N3.frac (728527619472128143371) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9180750493142728060097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1020083388126969784455289 + (728527619472128143371 : Int) * 9) * (9180750493142728060097601 : Int) = (1026640136702218937745628 : Int) * 9 * 1020083388126969784455289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH5)) = N3.frac (1026640136702218937745628) (9180750493142728060097601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9180750493142728060097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9180750493142728060097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1026640136702218937745628 : Int) * 9180750493142728060097601 = (1026640136702218937745628 : Int) * 9180750493142728060097601 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH5)) = q11EdgeS004G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 4 1 q11EdgeS004G033082P00LogH5 q11EdgeS004G033082P00LogH4 q11EdgeS004G033082P00LogH5_exact hBridge32
theorem q11EdgeS004G033082P00LogH3_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 3 3 = q11EdgeS004G033082P00LogH3 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH3 = N3.frac (1046969124121837857460078789102115648277246436085) (7283990831128186558723782410100205837277080514647) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH4 = N3.frac (1026640136702218937745628) (9180750493142728060097601) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9180750493142728060097601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (1026640136702218937745628 : Int) * (1040570118732598079817683201442886548182440073521 : Int) = (914143627034253948913655379889871442115194652 : Int) * 1020083388126969784455289 * 9180750493142728060097601 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH4) = N3.frac (914143627034253948913655379889871442115194652) (1040570118732598079817683201442886548182440073521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7283990831128186558723782410100205837277080514647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1040570118732598079817683201442886548182440073521 + (914143627034253948913655379889871442115194652 : Int) * 7) * (7283990831128186558723782410100205837277080514647 : Int) = (1046969124121837857460078789102115648277246436085 : Int) * 7 * 1040570118732598079817683201442886548182440073521 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH4)) = N3.frac (1046969124121837857460078789102115648277246436085) (7283990831128186558723782410100205837277080514647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7283990831128186558723782410100205837277080514647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7283990831128186558723782410100205837277080514647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1046969124121837857460078789102115648277246436085 : Int) * 7283990831128186558723782410100205837277080514647 = (1046969124121837857460078789102115648277246436085 : Int) * 7283990831128186558723782410100205837277080514647 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH4)) = q11EdgeS004G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 3 2 q11EdgeS004G033082P00LogH4 q11EdgeS004G033082P00LogH3 q11EdgeS004G033082P00LogH4_exact hBridge32
theorem q11EdgeS004G033082P00LogH2_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 2 4 = q11EdgeS004G033082P00LogH2 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH2 = N3.frac (7472229071904174740313246329298080513480568003347475733617525208417957408) (37151390230515115764608320711281031441975978546783090302896915683405589915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH3 = N3.frac (1046969124121837857460078789102115648277246436085) (7283990831128186558723782410100205837277080514647) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7283990831128186558723782410100205837277080514647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7430278046103023152921664142256206288395195709356618060579383136681117983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (1046969124121837857460078789102115648277246436085 : Int) * (7430278046103023152921664142256206288395195709356618060579383136681117983 : Int) = (8390205160230317478316437408374845017074458798171534607628414347367885 : Int) * 1020083388126969784455289 * 7283990831128186558723782410100205837277080514647 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH3) = N3.frac (8390205160230317478316437408374845017074458798171534607628414347367885) (7430278046103023152921664142256206288395195709356618060579383136681117983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7430278046103023152921664142256206288395195709356618060579383136681117983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37151390230515115764608320711281031441975978546783090302896915683405589915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7430278046103023152921664142256206288395195709356618060579383136681117983 + (8390205160230317478316437408374845017074458798171534607628414347367885 : Int) * 5) * (37151390230515115764608320711281031441975978546783090302896915683405589915 : Int) = (7472229071904174740313246329298080513480568003347475733617525208417957408 : Int) * 5 * 7430278046103023152921664142256206288395195709356618060579383136681117983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH3)) = N3.frac (7472229071904174740313246329298080513480568003347475733617525208417957408) (37151390230515115764608320711281031441975978546783090302896915683405589915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37151390230515115764608320711281031441975978546783090302896915683405589915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37151390230515115764608320711281031441975978546783090302896915683405589915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7472229071904174740313246329298080513480568003347475733617525208417957408 : Int) * 37151390230515115764608320711281031441975978546783090302896915683405589915 = (7472229071904174740313246329298080513480568003347475733617525208417957408 : Int) * 37151390230515115764608320711281031441975978546783090302896915683405589915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH3)) = q11EdgeS004G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 2 3 q11EdgeS004G033082P00LogH3 q11EdgeS004G033082P00LogH2 q11EdgeS004G033082P00LogH3_exact hBridge32
theorem q11EdgeS004G033082P00LogH1_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 1 5 = q11EdgeS004G033082P00LogH1 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH1 = N3.frac (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579) (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH2 = N3.frac (7472229071904174740313246329298080513480568003347475733617525208417957408) (37151390230515115764608320711281031441975978546783090302896915683405589915) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37151390230515115764608320711281031441975978546783090302896915683405589915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (7472229071904174740313246329298080513480568003347475733617525208417957408 : Int) * (37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435 : Int) = (59880977836952556441094092564332765535821371691809729778175667406388847747089927635367150966048 : Int) * 1020083388126969784455289 * 37151390230515115764608320711281031441975978546783090302896915683405589915 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH2) = N3.frac (59880977836952556441094092564332765535821371691809729778175667406388847747089927635367150966048) (37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435 + (59880977836952556441094092564332765535821371691809729778175667406388847747089927635367150966048 : Int) * 3) * (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 : Int) = (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579 : Int) * 3 * 37897516019971064284156700048182434240132218264421139310748516132276351898135686000482175986810435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH2)) = N3.frac (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579) (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579 : Int) * 113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 = (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579 : Int) * 113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH2)) = q11EdgeS004G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 1 4 q11EdgeS004G033082P00LogH2 q11EdgeS004G033082P00LogH1 q11EdgeS004G033082P00LogH2_exact hBridge32
theorem q11EdgeS004G033082P00LogH0_exact : hsum (q11EdgeS004G033082P00LogY ^ 2) 0 6 = q11EdgeS004G033082P00LogH0 := by
  have hBridge1 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt2 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge6 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge8 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P00LogH0 = N3.frac (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348) (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P00LogH1 = N3.frac (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579) (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305) := rfl
  have hInt19 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8013803814193409577081 : Int) * (38077158953481921953479982325875432536739682379496568500083043134495518441376955783388277439708579 : Int) * (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) = (101714293885020720646829054671051581629890361302658988336495483149079502845812080830887629632863709741182478580092492633 : Int) * 1020083388126969784455289 * 113692548059913192852470100144547302720396654793263417932245548396829055694407058001446527960431305 := rfl
  have hBridge23 : ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH1) = N3.frac (101714293885020720646829054671051581629890361302658988336495483149079502845812080830887629632863709741182478580092492633) (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 + (101714293885020720646829054671051581629890361302658988336495483149079502845812080830887629632863709741182478580092492633 : Int) * 1) * (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) = (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348 : Int) * 1 * 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH1)) = N3.frac (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348) (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348 : Int) * 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 = (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348 : Int) * 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P00LogY ^ 2) * q11EdgeS004G033082P00LogH1)) = q11EdgeS004G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 0 5 q11EdgeS004G033082P00LogH1 q11EdgeS004G033082P00LogH0 q11EdgeS004G033082P00LogH1_exact hBridge32
theorem q11EdgeS004G033082P00LogP0_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P00LogP0 := by
  have hBridge1 : q11EdgeS004G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P00LogP1_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P00LogP1 := by
  have hBridge1 : q11EdgeS004G033082P00LogP1 = N3.frac (8013803814193409577081) (1020083388126969784455289) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8013803814193409577081 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP0 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8013803814193409577081 : Int) * 1020083388126969784455289 = (8013803814193409577081 : Int) * 1020083388126969784455289 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP0 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 0 q11EdgeS004G033082P00LogP0 q11EdgeS004G033082P00LogP1 q11EdgeS004G033082P00LogP0_exact hBridge19
theorem q11EdgeS004G033082P00LogP2_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P00LogP2 := by
  have hBridge1 : q11EdgeS004G033082P00LogP2 = N3.frac (64221051572380839408989096838374651280480561) (1040570118732598079817683201442886548182440073521) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP1 = N3.frac (8013803814193409577081) (1020083388126969784455289) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8013803814193409577081 : Int) * (8013803814193409577081 : Int) * (1040570118732598079817683201442886548182440073521 : Int) = (64221051572380839408989096838374651280480561 : Int) * 1020083388126969784455289 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP1 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (64221051572380839408989096838374651280480561) (1040570118732598079817683201442886548182440073521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64221051572380839408989096838374651280480561 : Int) * 1040570118732598079817683201442886548182440073521 = (64221051572380839408989096838374651280480561 : Int) * 1040570118732598079817683201442886548182440073521 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP1 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 1 q11EdgeS004G033082P00LogP1 q11EdgeS004G033082P00LogP2 q11EdgeS004G033082P00LogP1_exact hBridge19
theorem q11EdgeS004G033082P00LogP3_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P00LogP3 := by
  have hBridge1 : q11EdgeS004G033082P00LogP3 = N3.frac (514654908042257234340589598338142481201685299010248254413451622441) (1061468292300431878988809163179458041199313672765231151511340448097302569) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP2 = N3.frac (64221051572380839408989096838374651280480561) (1040570118732598079817683201442886548182440073521) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1040570118732598079817683201442886548182440073521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1061468292300431878988809163179458041199313672765231151511340448097302569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64221051572380839408989096838374651280480561 : Int) * (8013803814193409577081 : Int) * (1061468292300431878988809163179458041199313672765231151511340448097302569 : Int) = (514654908042257234340589598338142481201685299010248254413451622441 : Int) * 1040570118732598079817683201442886548182440073521 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP2 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (514654908042257234340589598338142481201685299010248254413451622441) (1061468292300431878988809163179458041199313672765231151511340448097302569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1061468292300431878988809163179458041199313672765231151511340448097302569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1061468292300431878988809163179458041199313672765231151511340448097302569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (514654908042257234340589598338142481201685299010248254413451622441 : Int) * 1061468292300431878988809163179458041199313672765231151511340448097302569 = (514654908042257234340589598338142481201685299010248254413451622441 : Int) * 1061468292300431878988809163179458041199313672765231151511340448097302569 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP2 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 2 q11EdgeS004G033082P00LogP2 q11EdgeS004G033082P00LogP3 q11EdgeS004G033082P00LogP2_exact hBridge19
theorem q11EdgeS004G033082P00LogP4_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P00LogP4 := by
  have hBridge1 : q11EdgeS004G033082P00LogP4 = N3.frac (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721) (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP3 = N3.frac (514654908042257234340589598338142481201685299010248254413451622441) (1061468292300431878988809163179458041199313672765231151511340448097302569) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1061468292300431878988809163179458041199313672765231151511340448097302569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (514654908042257234340589598338142481201685299010248254413451622441 : Int) * (8013803814193409577081 : Int) * (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 : Int) = (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721 : Int) * 1061468292300431878988809163179458041199313672765231151511340448097302569 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP3 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721) (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721 : Int) * 1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 = (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721 : Int) * 1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP3 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 3 q11EdgeS004G033082P00LogP3 q11EdgeS004G033082P00LogP4 q11EdgeS004G033082P00LogP3_exact hBridge19
theorem q11EdgeS004G033082P00LogP5_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P00LogP5 := by
  have hBridge1 : q11EdgeS004G033082P00LogP5 = N3.frac (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401) (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP4 = N3.frac (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721) (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4124343465062399485834822615541360421656256750156395832651388087593097959987767098874721 : Int) * (8013803814193409577081 : Int) * (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 : Int) = (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401 : Int) * 1082786171999173265261620001376640978289491950412032551735671889493610054232448171442347885337441 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP4 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401) (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401 : Int) * 1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 = (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401 : Int) * 1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP4 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 4 q11EdgeS004G033082P00LogP4 q11EdgeS004G033082P00LogP5 q11EdgeS004G033082P00LogP4_exact hBridge19
theorem q11EdgeS004G033082P00LogP6_exact : (q11EdgeS004G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P00LogP6 := by
  have hBridge1 : q11EdgeS004G033082P00LogP6 = N3.frac (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481) (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761) := rfl
  have hBridge2 : q11EdgeS004G033082P00LogP5 = N3.frac (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401) (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449) := rfl
  have hBridge3 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hInt4 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge8 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge10 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge9.trans hBridge8
  have hInt11 : (1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33051679391360720272889245234269194714112067318382498471800699587348070332754569829961792152512780099611869401 : Int) * (8013803814193409577081 : Int) * (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 : Int) = (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481 : Int) * 1104532186949948524496998548505022785025748910040769138118808446196994321823357327121093535650319313512074777250142175449 * 1020083388126969784455289 := rfl
  have hBridge15 : (q11EdgeS004G033082P00LogP5 * (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481) (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481 : Int) * 1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 = (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481 : Int) * 1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 := rfl
  have hBridge19 : (q11EdgeS004G033082P00LogP5 * (q11EdgeS004G033082P00LogY ^ 2)) = q11EdgeS004G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00LogY ^ 2) 5 q11EdgeS004G033082P00LogP5 q11EdgeS004G033082P00LogP6 q11EdgeS004G033082P00LogP5_exact hBridge19
def q11EdgeS004G033082P00LogPositive : QI := ⟨((664412598297 : Rat) / 549755813888), ((332206299149 : Rat) / 274877906944)⟩
theorem q11EdgeS004G033082P00LogPositive_exact : logPos q11EdgeS004G033082P00LogArgument q11EdgeS004G033082P00LogK = q11EdgeS004G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P00LogArgument q11EdgeS004G033082P00LogK q11EdgeS004G033082P00LogDown q11EdgeS004G033082P00LogUp q11EdgeS004G033082P00LogY q11EdgeS004G033082P00LogH0 q11EdgeS004G033082P00LogP6 q11EdgeS004G033082P00LogPositive
    q11EdgeS004G033082P00LogDown_exact q11EdgeS004G033082P00LogUp_exact q11EdgeS004G033082P00LogY_exact q11EdgeS004G033082P00LogH0_exact q11EdgeS004G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00LogDown = N3.frac (460235962379) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P00LogUp = N3.frac (920471924759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P00LogY = N3.frac (-89519851509) (1009991776267) := rfl
  have hBridge7 : q11EdgeS004G033082P00LogH0 = N3.frac (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348) (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715) := rfl
  have hBridge8 : q11EdgeS004G033082P00LogP6 = N3.frac (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481) (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (460235962379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460235962378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1009991776267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009991776266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-89519851509 : Int) * 1 < (0 : Int) * 1009991776267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89519851508 rfl
  have hBridge16 : q11EdgeS004G033082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082P00LogY) = N3.frac (89519851509) (1009991776267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89519851509) (1009991776267))
  have hInt18 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-89519851509 : Int) * (38760340837133219078041778252346849057531102212729578822494791100043880766663318530069161377394039682663799682335068633348 : Int) * (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) = (-3469819956178394525117465871648395458394220868232653225761844768201902969615801352208959478004472341773716829132356714440636525522132 : Int) * 1009991776267 * 38658626543248198357394949197675797475901211851426919834158295616894801263817506449238273747761175972922617203754976140715 := rfl
  have hBridge22 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0) = N3.frac (-3469819956178394525117465871648395458394220868232653225761844768201902969615801352208959478004472341773716829132356714440636525522132) (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3469819956178394525117465871648395458394220868232653225761844768201902969615801352208959478004472341773716829132356714440636525522132 : Int) * (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) = (-6939639912356789050234931743296790916788441736465306451523689536403805939231602704417918956008944683547433658264713428881273051044264 : Int) * 1 * 39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) = N3.frac (-6939639912356789050234931743296790916788441736465306451523689536403805939231602704417918956008944683547433658264713428881273051044264) (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1137972819111989890879294587757376937202781263544679586610233802894726902770995159276323617565733554089704605094130199185309003740495541140904492316343472187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89519851509 : Int) * (264869674371984250105566834651062847933373224417241274206652578607381294289877742330676645718665179148619220375917180127095214798481 : Int) * (1137972819111989890879294587757376937202781263544679586610233802894726902770995159276323617565733554089704605094130199185309003740495541140904492316343472187 : Int) = (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 1009991776267 * 1126714935559195090995463213020843705687971853471796092855774150484008698098314848936030893879093630782184315207024999602604020457489613933999761 := rfl
  have hBridge32 : ((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) = N3.frac (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829) (1137972819111989890879294587757376937202781263544679586610233802894726902770995159276323617565733554089704605094130199185309003740495541140904492316343472187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1009991776267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-89519851509 : Int) * (-89519851509 : Int) * (1020083388126969784455289 : Int) = (8013803814193409577081 : Int) * 1009991776267 * 1009991776267 := rfl
  have hBridge37 : (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) = N3.frac (8013803814193409577081) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082P00LogY ^ 2) = (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogY) := pow_two q11EdgeS004G033082P00LogY
  have hBridge39 : (q11EdgeS004G033082P00LogY ^ 2) = N3.frac (8013803814193409577081) (1020083388126969784455289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1020083388126969784455289 - (8013803814193409577081 : Int) * 1) * (1020083388126969784455289 : Int) = (1012069584312776374878208 : Int) * 1 * 1020083388126969784455289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2)) = N3.frac (1012069584312776374878208) (1020083388126969784455289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1137972819111989890879294587757376937202781263544679586610233802894726902770995159276323617565733554089704605094130199185309003740495541140904492316343472187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1020083388126969784455289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1129032872609191838802957888616163893374237916648545289255897072702040506705373980884066823513829268168692473983248778338534762759429794534539933340521201664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1012069584312776374878208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 1020083388126969784455289 * (1129032872609191838802957888616163893374237916648545289255897072702040506705373980884066823513829268168692473983248778338534762759429794534539933340521201664 : Int) = (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 1137972819111989890879294587757376937202781263544679586610233802894726902770995159276323617565733554089704605094130199185309003740495541140904492316343472187 * (1012069584312776374878208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))) = N3.frac (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829) (1129032872609191838802957888616163893374237916648545289255897072702040506705373980884066823513829268168692473983248778338534762759429794534539933340521201664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1129032872609191838802957888616163893374237916648545289255897072702040506705373980884066823513829268168692473983248778338534762759429794534539933340521201664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * (564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 : Int) = (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 1 * 1129032872609191838802957888616163893374237916648545289255897072702040506705373980884066823513829268168692473983248778338534762759429794534539933340521201664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2)))) = N3.frac (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829) (564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G033082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G033082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((920471924759 : Int) * 549755813888 - (460235962379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (920471924758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (460235962379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (920471924758 : Int) = (1 : Int) * 1099511627776 * (460235962379 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) / q11EdgeS004G033082P00LogDown) = N3.frac (1) (920471924758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6939639912356789050234931743296790916788441736465306451523689536403805939231602704417918956008944683547433658264713428881273051044264 : Int) * 564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 - (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905) * (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) = (-3511699240690473572484217619088067181483250765288707287509597081246155676877939560607744516143744604633836932256354430214515450235717057141510682261865023471 : Int) * 39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 * 564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) = N3.frac (-3511699240690473572484217619088067181483250765288707287509597081246155676877939560607744516143744604633836932256354430214515450235717057141510682261865023471) (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3511699240690473572484217619088067181483250765288707287509597081246155676877939560607744516143744604633836932256354430214515450235717057141510682261865023471 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) * (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Int) = (2277260693894293723052014449754503914035109575043442438053392456719306340869407586176615502930755186837039712501678063221829567220276697327158675451345748533151265844621633 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogK : Rat) * L2.lo)) = N3.frac (2277260693894293723052014449754503914035109575043442438053392456719306340869407586176615502930755186837039712501678063221829567220276697327158675451345748533151265844621633) (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6939639912356789050234931743296790916788441736465306451523689536403805939231602704417918956008944683547433658264713428881273051044264 : Int) * 564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 + (23711093919017212899137060612238301976022218575307971926405490616884723476174085095206336900229107427073275650435453124659569376264478478757829 : Int) * 39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905) * (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) = (-3511699240688813795909886414185127587240394084150385732209325523211307292534757629964412330187080161050820894736459300918984968516990887285172168768351975441 : Int) * 39044894890457841954832876435014805200681220084440546461842150050960860863320999815996892171622105235392876044958981014600947389410905 * 564516436304595919401478944308081946687118958324272644627948536351020253352686990442033411756914634084346236991624389169267381379714897267269966670260600832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) = N3.frac (-3511699240688813795909886414185127587240394084150385732209325523211307292534757629964412330187080161050820894736459300918984968516990887285172168768351975441) (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (920471924758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3511699240688813795909886414185127587240394084150385732209325523211307292534757629964412330187080161050820894736459300918984968516990887285172168768351975441 : Int) * 920471924758 + (1 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) * (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) = (-3511699240667348637941211350676296366320842383975955452889767058506029782597707821224064167606634891352932208495603904525451445429733803441570707817214326801 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 * 920471924758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) / q11EdgeS004G033082P00LogDown)) = N3.frac (-3511699240667348637941211350676296366320842383975955452889767058506029782597707821224064167606634891352932208495603904525451445429733803441570707817214326801) (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3511699240667348637941211350676296366320842383975955452889767058506029782597707821224064167606634891352932208495603904525451445429733803441570707817214326801 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120) * (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Int) = (2277260693896499088670007081566894482722597359182533698094431766204057563423060171866947130420970278791447124323399574116125091950520090361310581573670762597816955090505407 : Int) * 19758075270660857179051763050782868134049163541349542561978198772285708867344044665471169411492012192952118294706853620924358348290021404354448833459121029120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) / q11EdgeS004G033082P00LogDown)) + ((q11EdgeS004G033082P00LogK : Rat) * L2.hi)) = N3.frac (2277260693896499088670007081566894482722597359182533698094431766204057563423060171866947130420970278791447124323399574116125091950520090361310581573670762597816955090505407) (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1328825196594 : Int) * 1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 ≤ (2277260693894293723052014449754503914035109575043442438053392456719306340869407586176615502930755186837039712501678063221829567220276697327158675451345748533151265844621633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1092120863819360432344958783687700144529733812749037125958880247789453215593332447896918502983460764195394758865770765300099941842418600353143152598184607654843194653278208 rfl
  have hInt115 : (2277260693894293723052014449754503914035109575043442438053392456719306340869407586176615502930755186837039712501678063221829567220276697327158675451345748533151265844621633 : Int) * 1099511627776 < ((1328825196594 : Int)+1) * 1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792156028905712159346226504816220232634073440263576414879189550898072425594721128140599942173782219904195380018473545167082060062071050788447808234327392345156805346721791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogK : Rat) * L2.lo))) = N3.frac (1328825196594) 1099511627776 := root129_rdn_cert (1328825196594 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1328825196596 : Int)-1) * 1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 < (2277260693896499088670007081566894482722597359182533698094431766204057563423060171866947130420970278791447124323399574116125091950520090361310581573670762597816955090505407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632669111574590638269568718633809150253472680874459319502663009474525561173131278881065324978232329676008577922516323774894311587630809422268579728338715653489453099384831 rfl
  have hInt119 : (2277260693896499088670007081566894482722597359182533698094431766204057563423060171866947130420970278791447124323399574116125091950520090361310581573670762597816955090505407 : Int) * 1099511627776 ≤ (1328825196596 : Int) * 1884276892725072591691185288503920377163807253012613540838069798687525641188053576037518445157242984099590138884244310467182001904489651141590960832512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251607781150481953421616569870111226910334572138154221335406789213000080014922297156453120179010654423581560961727986692287690316858841719322381104173284346510546900615168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) / q11EdgeS004G033082P00LogDown)) + ((q11EdgeS004G033082P00LogK : Rat) * L2.hi))) = N3.frac (1328825196596) 1099511627776 := root129_rup_cert (1328825196596 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082P00LogPositive.lo = N3.frac (664412598297) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G033082P00LogPositive.hi = N3.frac (332206299149) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1328825196594 : Int) * 549755813888 = (664412598297 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogK : Rat) * L2.lo))) = q11EdgeS004G033082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1328825196596 : Int) * 274877906944 = (332206299149 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082P00LogY * q11EdgeS004G033082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P00LogY) * q11EdgeS004G033082P00LogP6) / ((1 : Rat) - (q11EdgeS004G033082P00LogY ^ 2))))) + ((q11EdgeS004G033082P00LogUp - q11EdgeS004G033082P00LogDown) / q11EdgeS004G033082P00LogDown)) + ((q11EdgeS004G033082P00LogK : Rat) * L2.hi))) = q11EdgeS004G033082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082P00LogValue : QI := ⟨((664412598297 : Rat) / 549755813888), ((332206299149 : Rat) / 274877906944)⟩
theorem q11EdgeS004G033082P00LogValue_exact : logI q11EdgeS004G033082P00LogArgument = q11EdgeS004G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P00LogArgument q11EdgeS004G033082P00LogK q11EdgeS004G033082P00LogPositive q11EdgeS004G033082P00LogValue q11EdgeS004G033082P00LogK_exact q11EdgeS004G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00LogArgument = N3.frac (562762037236780860291066260179179134320561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (562762037236780860291066260179179134320561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562762037236780860291066260179179134320560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P00LogPositive.lo = N3.frac (664412598297) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P00LogPositive.hi = N3.frac (332206299149) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G033082P00LogValue.lo = N3.frac (664412598297) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P00LogValue.hi = N3.frac (332206299149) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (664412598297 : Int) * 549755813888 = (664412598297 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P00LogPositive.lo = q11EdgeS004G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (332206299149 : Int) * 274877906944 = (332206299149 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G033082P00LogPositive.hi = q11EdgeS004G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P00AtanMagnitude : Rat := ((634876964354221365831 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P00AtanReduced : Rat := ((399616412787500000000 : Rat) / 634876964354221365831)
def q11EdgeS004G033082P00AtanRatio : Rat := ((-306165241912664097493 : Rat) / 3738357095779385463324)
def q11EdgeS004G033082P00AtanDown : Rat := ((-45024088775 : Rat) / 549755813888)
def q11EdgeS004G033082P00AtanUp : Rat := ((-90048177549 : Rat) / 1099511627776)
def q11EdgeS004G033082P00AtanIndex : Nat := 3
theorem q11EdgeS004G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P00AtanArgument = q11EdgeS004G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P00AtanArgument = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (634876964354221365831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634876964354221365831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P00AtanMagnitude = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (634876964354221365831 : Int) * 399616412787500000000 = (634876964354221365831 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P00AtanArgument = q11EdgeS004G033082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P00AtanMagnitude = q11EdgeS004G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P00AtanMagnitude = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (634876964354221365831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235260551566721365830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (634876964354221365831 : Int) = (399616412787500000000 : Int) * 1 * (634876964354221365831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082P00AtanMagnitude) = N3.frac (399616412787500000000) (634876964354221365831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082P00AtanReduced = N3.frac (399616412787500000000) (634876964354221365831) := rfl
  have hInt14 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 634876964354221365831 = (399616412787500000000 : Int) * 634876964354221365831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082P00AtanMagnitude) = q11EdgeS004G033082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082P00AtanIndex_exact : atIdx q11EdgeS004G033082P00AtanReduced = q11EdgeS004G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P00AtanReduced = N3.frac (399616412787500000000) (634876964354221365831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (634876964354221365831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634876964354221365830 rfl
  have hInt12 : (1 : Int) * 634876964354221365831 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2562054337945778634169 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (634876964354221365831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634876964354221365830 rfl
  have hInt24 : (3 : Int) * 634876964354221365831 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1292300409237335902507 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (634876964354221365831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634876964354221365830 rfl
  have hInt36 : (5 : Int) * 634876964354221365831 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22546480528893170845 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P00AtanIndex]
theorem q11EdgeS004G033082P00AtanRatio_exact : (q11EdgeS004G033082P00AtanReduced - (q11EdgeS004G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P00AtanReduced * ((q11EdgeS004G033082P00AtanIndex : Rat) / 4)) = q11EdgeS004G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P00AtanReduced = N3.frac (399616412787500000000) (634876964354221365831) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2539507857416885463324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (3 : Int) * 634876964354221365831) * (2539507857416885463324 : Int) = (-306165241912664097493 : Int) * 634876964354221365831 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P00AtanReduced - ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-306165241912664097493) (2539507857416885463324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (634876964354221365831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211625654784740455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (3 : Int) * (211625654784740455277 : Int) = (99904103196875000000 : Int) * 634876964354221365831 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P00AtanReduced * ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (99904103196875000000) (211625654784740455277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (211625654784740455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211625654784740455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 211625654784740455277 + (99904103196875000000 : Int) * 1) * (211625654784740455277 : Int) = (311529757981615455277 : Int) * 1 * 211625654784740455277 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P00AtanReduced * ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (311529757981615455277) (211625654784740455277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2539507857416885463324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (211625654784740455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3738357095779385463324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311529757981615455277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-306165241912664097493 : Int) * 211625654784740455277 * (3738357095779385463324 : Int) = (-306165241912664097493 : Int) * 2539507857416885463324 * (311529757981615455277 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P00AtanReduced - ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P00AtanReduced * ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-306165241912664097493) (3738357095779385463324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P00AtanRatio = N3.frac (-306165241912664097493) (3738357095779385463324) := rfl
  have hInt35 : (3738357095779385463324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3738357095779385463324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-306165241912664097493 : Int) * 3738357095779385463324 = (-306165241912664097493 : Int) * 3738357095779385463324 := rfl
  have hBridge38 : ((q11EdgeS004G033082P00AtanReduced - ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P00AtanReduced * ((q11EdgeS004G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P00AtanDown_exact : rdn q11EdgeS004G033082P00AtanRatio = q11EdgeS004G033082P00AtanDown := by
  have hBridge1 : q11EdgeS004G033082P00AtanRatio = N3.frac (-306165241912664097493) (3738357095779385463324) := rfl
  have hInt2 : 0 < (3738357095779385463324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90048177550 : Int) * 3738357095779385463324 ≤ (-306165241912664097493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218336368046174410632 rfl
  have hInt4 : (-306165241912664097493 : Int) * 1099511627776 < ((-90048177550 : Int)+1) * 3738357095779385463324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520020727733211052691 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P00AtanRatio) = N3.frac (-90048177550) 1099511627776 := root129_rdn_cert (-90048177550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90048177550 : Int) * 549755813888 = (-45024088775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P00AtanRatio) = q11EdgeS004G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P00AtanUp_exact : rup q11EdgeS004G033082P00AtanRatio = q11EdgeS004G033082P00AtanUp := by
  have hBridge1 : q11EdgeS004G033082P00AtanRatio = N3.frac (-306165241912664097493) (3738357095779385463324) := rfl
  have hInt2 : 0 < (3738357095779385463324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90048177549 : Int)-1) * 3738357095779385463324 < (-306165241912664097493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218336368046174410631 rfl
  have hInt4 : (-306165241912664097493 : Int) * 1099511627776 ≤ (-90048177549 : Int) * 3738357095779385463324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520020727733211052692 rfl
  have hBridge5 : (rup q11EdgeS004G033082P00AtanRatio) = N3.frac (-90048177549) 1099511627776 := root129_rup_cert (-90048177549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P00AtanUp = N3.frac (-90048177549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90048177549 : Int) * 1099511627776 = (-90048177549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P00AtanRatio) = q11EdgeS004G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P00AtanH0 : Rat := ((1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G033082P00AtanH1 : Rat := ((1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G033082P00AtanH2 : Rat := ((19040457570451655307062871379513222545545060088135813335659919052767151637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G033082P00AtanH3 : Rat := ((8996124367785480852522334466603089418014745539039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G033082P00AtanH4 : Rat := ((3306301486810058501436359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P00AtanP1 : Rat := ((2027168570019081000625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082P00AtanP2 : Rat := ((4109412411273205709502664797084851250390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082P00AtanP3 : Rat := ((8330471681379367998236239203084611993349416767542985547119140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082P00AtanP4 : Rat := ((16887270365926262787847264069131423162694693682367119142269049107349102539215087890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082P00AtanP5 : Rat := ((34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082P00AtanP6 : Rat := ((69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082P00AtanH6_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 6 0 = q11EdgeS004G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P00AtanH5_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 5 1 = q11EdgeS004G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2027168570019081000625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH6)) = q11EdgeS004G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 5 0 q11EdgeS004G033082P00AtanH6 q11EdgeS004G033082P00AtanH5 q11EdgeS004G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57e874cd5a1a3f48 : q11EdgeS004G033082P00AtanH4 = N3.frac (3306301486810058501436359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanH4_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 4 2 = q11EdgeS004G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH4 = N3.frac (3306301486810058501436359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57e874cd5a1a3f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2027168570019081000625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2027168570019081000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH5) = N3.frac (-2027168570019081000625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2027168570019081000625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306301486810058501436359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH5)) = N3.frac (3306301486810058501436359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306301486810058501436359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306301486810058501436359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH5)) = q11EdgeS004G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 4 1 q11EdgeS004G033082P00AtanH5 q11EdgeS004G033082P00AtanH4 q11EdgeS004G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17830e71ee9fd29a : q11EdgeS004G033082P00AtanH3 = N3.frac (8996124367785480852522334466603089418014745539039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanH3_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 3 3 = q11EdgeS004G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH3 = N3.frac (8996124367785480852522334466603089418014745539039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17830e71ee9fd29a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH4 = N3.frac (3306301486810058501436359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57e874cd5a1a3f48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2027168570019081000625 : Int) * (3306301486810058501436359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6702430457068707694709347975558823729476724375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH4) = N3.frac (-6702430457068707694709347975558823729476724375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6702430457068707694709347975558823729476724375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996124367785480852522334466603089418014745539039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH4)) = N3.frac (8996124367785480852522334466603089418014745539039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996124367785480852522334466603089418014745539039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996124367785480852522334466603089418014745539039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH4)) = q11EdgeS004G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 3 2 q11EdgeS004G033082P00AtanH4 q11EdgeS004G033082P00AtanH3 q11EdgeS004G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a32b94bfb7ecd4d4 : q11EdgeS004G033082P00AtanH2 = N3.frac (19040457570451655307062871379513222545545060088135813335659919052767151637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanH2_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 2 4 = q11EdgeS004G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH2 = N3.frac (19040457570451655307062871379513222545545060088135813335659919052767151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a32b94bfb7ecd4d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH3 = N3.frac (8996124367785480852522334466603089418014745539039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_17830e71ee9fd29a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2027168570019081000625 : Int) * (8996124367785480852522334466603089418014745539039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18236660570357502341254374143738401729882796544099639050119619120899375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH3) = N3.frac (-18236660570357502341254374143738401729882796544099639050119619120899375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18236660570357502341254374143738401729882796544099639050119619120899375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19040457570451655307062871379513222545545060088135813335659919052767151637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH3)) = N3.frac (19040457570451655307062871379513222545545060088135813335659919052767151637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19040457570451655307062871379513222545545060088135813335659919052767151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19040457570451655307062871379513222545545060088135813335659919052767151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH3)) = q11EdgeS004G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 2 3 q11EdgeS004G033082P00AtanH3 q11EdgeS004G033082P00AtanH2 q11EdgeS004G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e8dc6d80c45f987 : q11EdgeS004G033082P00AtanH1 = N3.frac (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanH1_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 1 5 = q11EdgeS004G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH1 = N3.frac (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e8dc6d80c45f987
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH2 = N3.frac (19040457570451655307062871379513222545545060088135813335659919052767151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a32b94bfb7ecd4d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2027168570019081000625 : Int) * (19040457570451655307062871379513222545545060088135813335659919052767151637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7719643429120293465150725178189619571890225148203532013588806024371270315436749703673013354625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH2) = N3.frac (-7719643429120293465150725178189619571890225148203532013588806024371270315436749703673013354625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7719643429120293465150725178189619571890225148203532013588806024371270315436749703673013354625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH2)) = N3.frac (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH2)) = q11EdgeS004G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 1 4 q11EdgeS004G033082P00AtanH2 q11EdgeS004G033082P00AtanH1 q11EdgeS004G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ef2478049ddbacf : q11EdgeS004G033082P00AtanH0 = N3.frac (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanH0_exact : hsum (-q11EdgeS004G033082P00AtanDown ^ 2) 0 6 = q11EdgeS004G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge8 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (-2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P00AtanH0 = N3.frac (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ef2478049ddbacf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P00AtanH1 = N3.frac (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e8dc6d80c45f987
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2027168570019081000625 : Int) * (1919674908515138413695982142498242171339143933697057365868312019783959810369438121606109182279551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3891504639196143279573326708447392353808265191029562156061071395618055633041277798186376584584771736222964351555719375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH1) = N3.frac (-3891504639196143279573326708447392353808265191029562156061071395618055633041277798186376584584771736222964351555719375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3891504639196143279573326708447392353808265191029562156061071395618055633041277798186376584584771736222964351555719375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH1)) = N3.frac (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P00AtanDown ^ 2)) * q11EdgeS004G033082P00AtanH1)) = q11EdgeS004G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P00AtanDown ^ 2) 0 5 q11EdgeS004G033082P00AtanH1 q11EdgeS004G033082P00AtanH0 q11EdgeS004G033082P00AtanH1_exact hBridge33
theorem q11EdgeS004G033082P00AtanP0_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6e25f4311caec74 : q11EdgeS004G033082P00AtanP1 = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP1_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP1 = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6e25f4311caec74
  have hBridge2 : q11EdgeS004G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP0 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2027168570019081000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2027168570019081000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP0 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 0 q11EdgeS004G033082P00AtanP0 q11EdgeS004G033082P00AtanP1 q11EdgeS004G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29b3392bdc2ae395 : q11EdgeS004G033082P00AtanP2 = N3.frac (4109412411273205709502664797084851250390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP2_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP2 = N3.frac (4109412411273205709502664797084851250390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29b3392bdc2ae395
  have hBridge2 : q11EdgeS004G033082P00AtanP1 = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b6e25f4311caec74
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2027168570019081000625 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4109412411273205709502664797084851250390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP1 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (4109412411273205709502664797084851250390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4109412411273205709502664797084851250390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4109412411273205709502664797084851250390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP1 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 1 q11EdgeS004G033082P00AtanP1 q11EdgeS004G033082P00AtanP2 q11EdgeS004G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a06ef05e2f81b04 : q11EdgeS004G033082P00AtanP3 = N3.frac (8330471681379367998236239203084611993349416767542985547119140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP3_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP3 = N3.frac (8330471681379367998236239203084611993349416767542985547119140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a06ef05e2f81b04
  have hBridge2 : q11EdgeS004G033082P00AtanP2 = N3.frac (4109412411273205709502664797084851250390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29b3392bdc2ae395
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4109412411273205709502664797084851250390625 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8330471681379367998236239203084611993349416767542985547119140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP2 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (8330471681379367998236239203084611993349416767542985547119140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8330471681379367998236239203084611993349416767542985547119140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8330471681379367998236239203084611993349416767542985547119140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP2 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 2 q11EdgeS004G033082P00AtanP2 q11EdgeS004G033082P00AtanP3 q11EdgeS004G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4de4cc51e088a7d4 : q11EdgeS004G033082P00AtanP4 = N3.frac (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP4_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP4 = N3.frac (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4de4cc51e088a7d4
  have hBridge2 : q11EdgeS004G033082P00AtanP3 = N3.frac (8330471681379367998236239203084611993349416767542985547119140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a06ef05e2f81b04
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8330471681379367998236239203084611993349416767542985547119140625 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP3 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP3 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 3 q11EdgeS004G033082P00AtanP3 q11EdgeS004G033082P00AtanP4 q11EdgeS004G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_653ec8508f142bb5 : q11EdgeS004G033082P00AtanP5 = N3.frac (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP5_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP5 = N3.frac (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_653ec8508f142bb5
  have hBridge2 : q11EdgeS004G033082P00AtanP4 = N3.frac (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4de4cc51e088a7d4
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16887270365926262787847264069131423162694693682367119142269049107349102539215087890625 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP4 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP4 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 4 q11EdgeS004G033082P00AtanP4 q11EdgeS004G033082P00AtanP5 q11EdgeS004G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b8815153a260f40 : q11EdgeS004G033082P00AtanP6 = N3.frac (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanP6_exact : (q11EdgeS004G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P00AtanP6 = N3.frac (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b8815153a260f40
  have hBridge2 : q11EdgeS004G033082P00AtanP5 = N3.frac (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_653ec8508f142bb5
  have hBridge3 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45024088775 : Int) * (-45024088775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2027168570019081000625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P00AtanDown ^ 2) = (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanDown) := pow_two q11EdgeS004G033082P00AtanDown
  have hBridge10 : (q11EdgeS004G033082P00AtanDown ^ 2) = N3.frac (2027168570019081000625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34233343719220344877491334680392356122892316267246704053490605386037741875139502559306549835300445556640625 : Int) * (2027168570019081000625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P00AtanP5 * (q11EdgeS004G033082P00AtanDown ^ 2)) = N3.frac (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P00AtanP5 * (q11EdgeS004G033082P00AtanDown ^ 2)) = q11EdgeS004G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P00AtanDown ^ 2) 5 q11EdgeS004G033082P00AtanP5 q11EdgeS004G033082P00AtanP6 q11EdgeS004G033082P00AtanP5_exact hBridge19
def q11EdgeS004G033082P00AtanSeries : QI := ⟨((-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475 : Rat) / (9009 * 2 ^ 507)), ((-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G033082P00AtanShifted : QI := ⟨((1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082P00AtanPositive : QI := ⟨((1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082P00AtanValue : QI := ⟨((554709765313 : Rat) / 549755813888), ((277354882657 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3fa504c1b939d8ca : q11EdgeS004G033082P00AtanSeries.lo = N3.frac (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_752e2d4459aa01d1 : q11EdgeS004G033082P00AtanSeries.hi = N3.frac (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanSeries_exact : atser q11EdgeS004G033082P00AtanRatio = q11EdgeS004G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P00AtanRatio q11EdgeS004G033082P00AtanDown q11EdgeS004G033082P00AtanUp q11EdgeS004G033082P00AtanH0 q11EdgeS004G033082P00AtanP6 q11EdgeS004G033082P00AtanSeries
    q11EdgeS004G033082P00AtanDown_exact q11EdgeS004G033082P00AtanUp_exact q11EdgeS004G033082P00AtanH0_exact q11EdgeS004G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00AtanDown = N3.frac (-45024088775) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P00AtanUp = N3.frac (-90048177549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P00AtanH0 = N3.frac (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ef2478049ddbacf
  have hBridge7 : q11EdgeS004G033082P00AtanP6 = N3.frac (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b8815153a260f40
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45024088775 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45024088774 rfl
  have hBridge11 : q11EdgeS004G033082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-45024088775 : Int) * (1743666274183291798743426659813122167129088330932653928460781637669488196376403007239259160352071006764832600274532183857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-78506985122802020568353475379127737362740459896728389021370731560320920662465802313117372100923605263683448542774626417572189905175 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) = N3.frac (-78506985122802020568353475379127737362740459896728389021370731560320920662465802313117372100923605263683448542774626417572189905175) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082P00AtanDown) = N3.frac (45024088775) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45024088775) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45024088775 : Int) * (69396758434263594493113217336562507306043011753888369756830786055922271437858278472653924341556057116391991233885288238525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) = N3.frac (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat)) = N3.frac (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-78506985122802020568353475379127737362740459896728389021370731560320920662465802313117372100923605263683448542774626417572189905175 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) - (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat))) = N3.frac (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-78506985122802020568353475379127737362740459896728389021370731560320920662465802313117372100923605263683448542774626417572189905175 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3124525812441514080208530623487259382283866655175438411371574474034876463717778025821441699406353337247403521013473005817830562591552734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-308454644338932862940347573198417832592934288792300705397969360599709240251498993057566807371359999357408993231121669465291033198936444130220372954217375725 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) + (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat))) = N3.frac (-308454644338932862940347573198417832592934288792300705397969360599709240251498993057566807371359999357408993231121669465291033198936444130220372954217375725) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-90048177549 : Int) * 549755813888 - (-45024088775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G033082P00AtanUp - q11EdgeS004G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-308454644338932862940347573198417832592934288792300705397969360599709240251498993057566807371359999357408993231121669465291033198936444130220372954217375725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) + (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P00AtanUp - q11EdgeS004G033082P00AtanDown)) = N3.frac (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082P00AtanSeries.lo = N3.frac (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa504c1b939d8ca
  have hBridge53 : q11EdgeS004G033082P00AtanSeries.hi = N3.frac (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752e2d4459aa01d1
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) - (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat))) = q11EdgeS004G033082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082P00AtanDown * q11EdgeS004G033082P00AtanH0) + (((-q11EdgeS004G033082P00AtanDown) * q11EdgeS004G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P00AtanUp - q11EdgeS004G033082P00AtanDown)) = q11EdgeS004G033082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b0196237e3be83f2 : q11EdgeS004G033082P00AtanShifted.lo = N3.frac (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84735e12233668df : q11EdgeS004G033082P00AtanShifted.hi = N3.frac (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanShifted_exact : atanS q11EdgeS004G033082P00AtanReduced = q11EdgeS004G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P00AtanReduced q11EdgeS004G033082P00AtanRatio q11EdgeS004G033082P00AtanIndex q11EdgeS004G033082P00AtanSeries q11EdgeS004G033082P00AtanShifted
    q11EdgeS004G033082P00AtanIndex_exact q11EdgeS004G033082P00AtanRatio_exact q11EdgeS004G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P00AtanSeries.lo = N3.frac (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa504c1b939d8ca
  have hBridge9 : q11EdgeS004G033082P00AtanSeries.hi = N3.frac (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_752e2d4459aa01d1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-308454644338937193533123617136933001616378442133804550837153433757347401253720005396345520211703787875604370436847094366571157872522507643380124846307219475 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P00AtanSeries.lo) = N3.frac (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-308454644335499777895206365433218026752699103825444123285265658805508783092164889786689455263002597296557064621724833427391527307131623474349436899246139373 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P00AtanSeries.hi) = N3.frac (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P00AtanShifted.lo = N3.frac (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0196237e3be83f2
  have hBridge21 : q11EdgeS004G033082P00AtanShifted.hi = N3.frac (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84735e12233668df
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P00AtanSeries.lo) = q11EdgeS004G033082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P00AtanSeries.hi) = q11EdgeS004G033082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_60d148fcc17c9131 : q11EdgeS004G033082P00AtanPositive.lo = N3.frac (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7066ced515317047 : q11EdgeS004G033082P00AtanPositive.hi = N3.frac (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P00AtanPositive_exact : atanP q11EdgeS004G033082P00AtanMagnitude = q11EdgeS004G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P00AtanMagnitude q11EdgeS004G033082P00AtanReduced q11EdgeS004G033082P00AtanShifted q11EdgeS004G033082P00AtanPositive
    q11EdgeS004G033082P00AtanReduced_exact q11EdgeS004G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00AtanMagnitude = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (634876964354221365831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235260551566721365830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082P00AtanShifted.lo = N3.frac (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0196237e3be83f2
  have hBridge24 : q11EdgeS004G033082P00AtanShifted.hi = N3.frac (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84735e12233668df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1011171285202171309240539637380610020749534497055495190227948117979671424147167062208501796239702683724602247465165338898218400184431517547127195781364876759323342804448303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P00AtanShifted.hi) = N3.frac (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1011171285200532221734392267695440978804378023879665986064652038267510707894993947423613119678207458842781540864676646628985416668231476577261821767043797059439771228212177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P00AtanShifted.lo) = N3.frac (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082P00AtanPositive.lo = N3.frac (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60d148fcc17c9131
  have hBridge46 : q11EdgeS004G033082P00AtanPositive.hi = N3.frac (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7066ced515317047
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P00AtanShifted.hi) = q11EdgeS004G033082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P00AtanShifted.lo) = q11EdgeS004G033082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082P00AtanValue_exact : atanI q11EdgeS004G033082P00AtanArgument = q11EdgeS004G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P00AtanArgument q11EdgeS004G033082P00AtanMagnitude q11EdgeS004G033082P00AtanPositive q11EdgeS004G033082P00AtanValue
    q11EdgeS004G033082P00AtanMagnitude_exact q11EdgeS004G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00AtanArgument = N3.frac (634876964354221365831) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (634876964354221365831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634876964354221365831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P00AtanPositive.lo = N3.frac (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60d148fcc17c9131
  have hBridge10 : q11EdgeS004G033082P00AtanPositive.hi = N3.frac (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7066ced515317047
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1109419530626 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 988024824370967211655030300310942076517258786402569262372728071436691285222976347373291112116248821593589900648902942348878123251272343877580395990835497478395831204708352 rfl
  have hInt13 : (1816144752207557319906551259575615376824859156988929438420462810569232037057020151244697171985381221486173732270900712665530283343367810505497776383993392789441906186292177 : Int) * 1099511627776 < ((1109419530626 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 811900467776026325146045504054282579386044936302629143905041211716267050458768834813194499563687125169858471989353202653687688773988978511179168526540502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P00AtanPositive.lo) = N3.frac (1109419530626) 1099511627776 := root129_rdn_cert (1109419530626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1109419530628 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 990295314070566463153670518350643649021087030942534392890803606150207892626681384543516114469717588151017935763025741324531592049607285936354266859471546286329696782123007 rfl
  have hInt17 : (1816144752209196407421698255721519386454021009186584765863275408894918745340582112445350640225285172278926866929789084668580508722759132200375979458440779101269275585115183 : Int) * 1099511627776 ≤ (1109419530628 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 809629978076427073647405286014581006882216691762664013386965677002750443055063797642969497210218358612430436875230403678034219975654036452405297657904453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G033082P00AtanPositive.hi) = N3.frac (1109419530628) 1099511627776 := root129_rup_cert (1109419530628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P00AtanValue.lo = N3.frac (554709765313) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G033082P00AtanValue.hi = N3.frac (277354882657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109419530626 : Int) * 549755813888 = (554709765313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P00AtanPositive.lo) = q11EdgeS004G033082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1109419530628 : Int) * 274877906944 = (277354882657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P00AtanPositive.hi) = q11EdgeS004G033082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P00 : EV := ⟨⟨((203816786735 : Rat) / 549755813888), ((407633573475 : Rat) / 1099511627776)⟩, ⟨((664412598297 : Rat) / 1099511627776), ((332206299149 : Rat) / 549755813888)⟩, ⟨((554709765313 : Rat) / 549755813888), ((277354882657 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G033082P00AtU_exact : edge q11EdgeS004G033082P00U q11EdgeS004G033082Y = q11EdgeS004G033082P00 := by
  refine q11Edge082_exact q11EdgeS004G033082P00U q11EdgeS004G033082Y q11EdgeS004G033082P00LogArgument q11EdgeS004G033082P00AtanArgument q11EdgeS004G033082P00LogValue q11EdgeS004G033082P00AtanValue q11EdgeS004G033082P00
    q11EdgeS004G033082P00LogArgument_exact q11EdgeS004G033082P00AtanArgument_exact q11EdgeS004G033082P00LogValue_exact q11EdgeS004G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P00U = N3.frac (634876964354221365831) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (634876964354221365831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634876964354221365831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P00LogValue.lo = N3.frac (664412598297) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P00LogValue.hi = N3.frac (332206299149) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (664412598297 : Int) * (1099511627776 : Int) = (664412598297 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) = N3.frac (664412598297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (332206299149 : Int) * (549755813888 : Int) = (332206299149 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) = N3.frac (332206299149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P00AtanValue.lo = N3.frac (554709765313) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G033082P00AtanValue.hi = N3.frac (277354882657) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((664412598297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-435099029479 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-435099029479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (634876964354221365831 : Int) * (-435099029479 : Int) * (450740796106178254368113950720000 : Int) = (-276234351029095394249793912332049 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (-276234351029095394249793912332049) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (554709765313 : Int) * (1408564987831807044900356096 : Int) = (1385444540953606607124921875 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.lo) = N3.frac (1385444540953606607124921875) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-276234351029095394249793912332049 : Int) * 1408564987831807044900356096 + (1385444540953606607124921875 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (167107902076058720030181087667951 : Int) * 450740796106178254368113950720000 * 1408564987831807044900356096 := rfl
  have hBridge57 : ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.lo)) = N3.frac (167107902076058720030181087667951) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((332206299149 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-217549514739 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-217549514739) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (634876964354221365831 : Int) * (-217549514739 : Int) * (225370398053089127184056975360000 : Int) = (-138117175514230258642719845483109 : Int) * 409946365931480845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (-138117175514230258642719845483109) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (277354882657 : Int) * (704282493915903522450178048 : Int) = (692722270478052104852421875 : Int) * 81989273186296169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.hi) = N3.frac (692722270478052104852421875) (704282493915903522450178048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-138117175514230258642719845483109 : Int) * 704282493915903522450178048 + (692722270478052104852421875 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (83553951038746414910055154516891 : Int) * 225370398053089127184056975360000 * 704282493915903522450178048 := rfl
  have hBridge77 : ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.hi)) = N3.frac (83553951038746414910055154516891) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (407633573470 : Int) * 450740796106178254368113950720000 ≤ (167107902076058720030181087667951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405629646062536993685884398206976 rfl
  have hInt80 : (167107902076058720030181087667951 : Int) * 1099511627776 < ((407633573470 : Int)+1) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45111150043641260682229552513023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.lo))) = N3.frac (407633573470) 1099511627776 := root129_rdn_cert (407633573470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((407633573475 : Int)-1) * 225370398053089127184056975360000 < (83553951038746414910055154516891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89743425586199785993254696124415 rfl
  have hInt84 : (83553951038746414910055154516891 : Int) * 1099511627776 ≤ (407633573475 : Int) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135626972466889341190802279235584 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.hi))) = N3.frac (407633573475) 1099511627776 := root129_rup_cert (407633573475 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P00.g.lo = N3.frac (203816786735) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (407633573470 : Int) * 549755813888 = (203816786735 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.lo))) = q11EdgeS004G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P00.g.hi = N3.frac (407633573475) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407633573475 : Int) * 1099511627776 = (407633573475 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P00AtanValue.hi))) = q11EdgeS004G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P00.l.lo = N3.frac (664412598297) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (664412598297 : Int) * 1099511627776 = (664412598297 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.lo) = q11EdgeS004G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P00.l.hi = N3.frac (332206299149) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (332206299149 : Int) * 549755813888 = (332206299149 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P00LogValue.hi) = q11EdgeS004G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P00.a.lo = N3.frac (554709765313) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (554709765313 : Int) * 549755813888 = (554709765313 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G033082P00AtanValue.lo = q11EdgeS004G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P00.a.hi = N3.frac (277354882657) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (277354882657 : Int) * 274877906944 = (277354882657 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G033082P00AtanValue.hi = q11EdgeS004G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P00_exact : edge (q11EdgeS004G033082X - pinnedEdge 0) q11EdgeS004G033082Y = q11EdgeS004G033082P00 := by
  rw [q11EdgeS004G033082P00U_exact]
  exact q11EdgeS004G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
