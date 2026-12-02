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
def q11EdgeS004G033082P02U : Rat := ((532390372871351154581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082P02LogArgument : Rat := ((443132786495245908939425272853641757285561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082P02AtanArgument : Rat := ((532390372871351154581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082P02U_exact : q11EdgeS004G033082X - pinnedEdge 2 = q11EdgeS004G033082P02U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (16 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (532390372871351154581 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 2) = N3.frac (532390372871351154581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P02U = N3.frac (532390372871351154581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (532390372871351154581 : Int) * 409946365931480845000 = (532390372871351154581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 2) = q11EdgeS004G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P02LogArgument_exact : q11EdgeS004G033082P02U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P02LogArgument := by
  have hBridge1 : q11EdgeS004G033082P02U = N3.frac (532390372871351154581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (532390372871351154581 : Int) * (532390372871351154581 : Int) * (168056022940427598817413414601914025000000 : Int) = (283439509126096315419269022853641757285561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082P02U * q11EdgeS004G033082P02U) = N3.frac (283439509126096315419269022853641757285561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02U ^ 2) = (q11EdgeS004G033082P02U * q11EdgeS004G033082P02U) := pow_two q11EdgeS004G033082P02U
  have hBridge8 : (q11EdgeS004G033082P02U ^ 2) = N3.frac (283439509126096315419269022853641757285561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((283439509126096315419269022853641757285561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P02U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P02LogArgument = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 = (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P02U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P02AtanArgument_exact : q11EdgeS004G033082P02U / q11EdgeS004G033082Y = q11EdgeS004G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P02U = N3.frac (532390372871351154581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (532390372871351154581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (532390372871351154581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P02U / q11EdgeS004G033082Y) = N3.frac (532390372871351154581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P02AtanArgument = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (532390372871351154581 : Int) * 399616412787500000000 = (532390372871351154581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P02U / q11EdgeS004G033082Y) = q11EdgeS004G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P02LogK : Int := 1
def q11EdgeS004G033082P02LogDown : Rat := ((1449604848655 : Rat) / 1099511627776)
def q11EdgeS004G033082P02LogUp : Rat := ((90600303041 : Rat) / 68719476736)
def q11EdgeS004G033082P02LogY : Rat := ((350093220879 : Rat) / 2549116476431)
theorem q11EdgeS004G033082P02LogK_exact : logRed q11EdgeS004G033082P02LogArgument = q11EdgeS004G033082P02LogK := by
  have hBridge1 : q11EdgeS004G033082P02LogArgument = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (74705600679455078150400979367239001972041 : Int) * 443132786495245908939425272853641757285561 + (-196984912630134827694432282510261260870407 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P02LogArgument.num = (443132786495245908939425272853641757285561 : Int) ∧ q11EdgeS004G033082P02LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (74705600679455078150400979367239001972041) (-196984912630134827694432282510261260870407) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 443132786495245908939425272853641757285561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (443132786495245908939425272853641757285561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 443132786495245908939425272853641757285561 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (443132786495245908939425272853641757285561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P02LogArgument / pow2z (2 : Int)) = N3.frac (443132786495245908939425272853641757285561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (443132786495245908939425272853641757285561 : Int) * 3 ≤ (4 : Int) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1359498007561103854260338815069699128143317 rfl
  have hBridge42 : (q11EdgeS004G033082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (672224091761710395269653658407656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672224091761710395269653658407656099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (443132786495245908939425272853641757285561 : Int) * 3 < (2 : Int) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15049824037683063721031498254386928143316 rfl
  have hBridge46 : (q11EdgeS004G033082P02LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 443132786495245908939425272853641757285561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082P02LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G033082P02LogDown_exact : rdn (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK) = q11EdgeS004G033082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogArgument = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (443132786495245908939425272853641757285561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK) = N3.frac (443132786495245908939425272853641757285561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1449604848655 : Int) * 336112045880855197634826829203828050000000 ≤ (443132786495245908939425272853641757285561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62984493988891832071898595718509621342336 rfl
  have hInt18 : (443132786495245908939425272853641757285561 : Int) * 1099511627776 < ((1449604848655 : Int)+1) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273127551891963365562928233485318428657663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK)) = N3.frac (1449604848655) 1099511627776 := root129_rdn_cert (1449604848655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P02LogDown = N3.frac (1449604848655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449604848655 : Int) * 1099511627776 = (1449604848655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK)) = q11EdgeS004G033082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P02LogUp_exact : rup (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK) = q11EdgeS004G033082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogArgument = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (443132786495245908939425272853641757285561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (443132786495245908939425272853641757285561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK) = N3.frac (443132786495245908939425272853641757285561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1449604848656 : Int)-1) * 336112045880855197634826829203828050000000 < (443132786495245908939425272853641757285561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984493988891832071898595718509621342335 rfl
  have hInt18 : (443132786495245908939425272853641757285561 : Int) * 1099511627776 ≤ (1449604848656 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273127551891963365562928233485318428657664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK)) = N3.frac (1449604848656) 1099511627776 := root129_rup_cert (1449604848656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P02LogUp = N3.frac (90600303041) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449604848656 : Int) * 68719476736 = (90600303041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P02LogArgument / pow2z q11EdgeS004G033082P02LogK)) = q11EdgeS004G033082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P02LogY_exact : logCoordinate q11EdgeS004G033082P02LogDown = q11EdgeS004G033082P02LogY := by
  have hBridge1 : q11EdgeS004G033082P02LogDown = N3.frac (1449604848655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1449604848655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (350093220879 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P02LogDown - (1 : Rat)) = N3.frac (350093220879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1449604848655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2549116476431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P02LogDown + (1 : Rat)) = N3.frac (2549116476431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350093220879 : Int) * 1099511627776 * (2549116476431 : Int) = (350093220879 : Int) * 1099511627776 * (2549116476431 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P02LogDown - (1 : Rat)) / (q11EdgeS004G033082P02LogDown + (1 : Rat))) = N3.frac (350093220879) (2549116476431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P02LogDown = ((q11EdgeS004G033082P02LogDown - (1 : Rat)) / (q11EdgeS004G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P02LogDown = N3.frac (350093220879) (2549116476431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt23 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350093220879 : Int) * 2549116476431 = (350093220879 : Int) * 2549116476431 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P02LogDown = q11EdgeS004G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P02LogH0 : Rat := ((641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276 : Rat) / 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055)
def q11EdgeS004G033082P02LogH1 : Rat := ((99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143 : Rat) / 294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765)
def q11EdgeS004G033082P02LogH2 : Rat := ((3059348056293616070824557299650982709996850622223011782850977527351942071456 : Rat) / 15090400633933416826898971227363045235001716896035183971977604971690911714455)
def q11EdgeS004G033082P02LogH3 : Rat := ((67340335090037940874240679067603102059170308306193 : Rat) / 464463302117553690118178073254853149937583102144331)
def q11EdgeS004G033082P02LogH4 : Rat := ((72581030284280857297269140 : Rat) / 643301486230787700871278339)
def q11EdgeS004G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P02LogP1 : Rat := ((122565263305432281532641 : Rat) / 6497994810411996978497761)
def q11EdgeS004G033082P02LogP2 : Rat := ((15022243769129944922765253101400472451948434881 : Rat) / 42223936556141244556198006659532104539780282013121)
def q11EdgeS004G033082P02LogP3 : Rat := ((1841205263001801168779097340232417650306992556287461110362059864450721 : Rat) / 274370920616971215034526749588419004272758489018821526763229181303471122081)
def q11EdgeS004G033082P02LogP4 : Rat := ((225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161 : Rat) / 1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641)
def q11EdgeS004G033082P02LogP5 : Rat := ((27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201 : Rat) / 11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801)
def q11EdgeS004G033082P02LogP6 : Rat := ((3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841 : Rat) / 75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561)
theorem q11EdgeS004G033082P02LogH6_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 6 0 = q11EdgeS004G033082P02LogH6 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P02LogH5_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 5 1 = q11EdgeS004G033082P02LogH5 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6497994810411996978497761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH6)) = q11EdgeS004G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 5 0 q11EdgeS004G033082P02LogH6 q11EdgeS004G033082P02LogH5 q11EdgeS004G033082P02LogH6_exact hBridge32
theorem q11EdgeS004G033082P02LogH4_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 4 2 = q11EdgeS004G033082P02LogH4 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH4 = N3.frac (72581030284280857297269140) (643301486230787700871278339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71477942914531966763475371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (1 : Int) * (71477942914531966763475371 : Int) = (122565263305432281532641 : Int) * 6497994810411996978497761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH5) = N3.frac (122565263305432281532641) (71477942914531966763475371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71477942914531966763475371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643301486230787700871278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71477942914531966763475371 + (122565263305432281532641 : Int) * 9) * (643301486230787700871278339 : Int) = (72581030284280857297269140 : Int) * 9 * 71477942914531966763475371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH5)) = N3.frac (72581030284280857297269140) (643301486230787700871278339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643301486230787700871278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643301486230787700871278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72581030284280857297269140 : Int) * 643301486230787700871278339 = (72581030284280857297269140 : Int) * 643301486230787700871278339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH5)) = q11EdgeS004G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 4 1 q11EdgeS004G033082P02LogH5 q11EdgeS004G033082P02LogH4 q11EdgeS004G033082P02LogH5_exact hBridge32
theorem q11EdgeS004G033082P02LogH3_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 3 3 = q11EdgeS004G033082P02LogH3 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH3 = N3.frac (67340335090037940874240679067603102059170308306193) (464463302117553690118178073254853149937583102144331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH4 = N3.frac (72581030284280857297269140) (643301486230787700871278339) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643301486230787700871278339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (72581030284280857297269140 : Int) * (464463302117553690118178073254853149937583102144331 : Int) = (988434787530270857358097174052652068087007999860 : Int) * 6497994810411996978497761 * 643301486230787700871278339 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH4) = N3.frac (988434787530270857358097174052652068087007999860) (464463302117553690118178073254853149937583102144331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 464463302117553690118178073254853149937583102144331 + (988434787530270857358097174052652068087007999860 : Int) * 7) * (464463302117553690118178073254853149937583102144331 : Int) = (67340335090037940874240679067603102059170308306193 : Int) * 7 * 464463302117553690118178073254853149937583102144331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH4)) = N3.frac (67340335090037940874240679067603102059170308306193) (464463302117553690118178073254853149937583102144331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67340335090037940874240679067603102059170308306193 : Int) * 464463302117553690118178073254853149937583102144331 = (67340335090037940874240679067603102059170308306193 : Int) * 464463302117553690118178073254853149937583102144331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH4)) = q11EdgeS004G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 3 2 q11EdgeS004G033082P02LogH4 q11EdgeS004G033082P02LogH3 q11EdgeS004G033082P02LogH4_exact hBridge32
theorem q11EdgeS004G033082P02LogH2_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 2 4 = q11EdgeS004G033082P02LogH2 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH2 = N3.frac (3059348056293616070824557299650982709996850622223011782850977527351942071456) (15090400633933416826898971227363045235001716896035183971977604971690911714455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH3 = N3.frac (67340335090037940874240679067603102059170308306193) (464463302117553690118178073254853149937583102144331) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (464463302117553690118178073254853149937583102144331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3018080126786683365379794245472609047000343379207036794395520994338182342891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (67340335090037940874240679067603102059170308306193 : Int) * (3018080126786683365379794245472609047000343379207036794395520994338182342891 : Int) = (8253585901386541088952610835674732599301448603194997691091306602751945713 : Int) * 6497994810411996978497761 * 464463302117553690118178073254853149937583102144331 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH3) = N3.frac (8253585901386541088952610835674732599301448603194997691091306602751945713) (3018080126786683365379794245472609047000343379207036794395520994338182342891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3018080126786683365379794245472609047000343379207036794395520994338182342891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15090400633933416826898971227363045235001716896035183971977604971690911714455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3018080126786683365379794245472609047000343379207036794395520994338182342891 + (8253585901386541088952610835674732599301448603194997691091306602751945713 : Int) * 5) * (15090400633933416826898971227363045235001716896035183971977604971690911714455 : Int) = (3059348056293616070824557299650982709996850622223011782850977527351942071456 : Int) * 5 * 3018080126786683365379794245472609047000343379207036794395520994338182342891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH3)) = N3.frac (3059348056293616070824557299650982709996850622223011782850977527351942071456) (15090400633933416826898971227363045235001716896035183971977604971690911714455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15090400633933416826898971227363045235001716896035183971977604971690911714455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15090400633933416826898971227363045235001716896035183971977604971690911714455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3059348056293616070824557299650982709996850622223011782850977527351942071456 : Int) * 15090400633933416826898971227363045235001716896035183971977604971690911714455 = (3059348056293616070824557299650982709996850622223011782850977527351942071456 : Int) * 15090400633933416826898971227363045235001716896035183971977604971690911714455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH3)) = q11EdgeS004G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 2 3 q11EdgeS004G033082P02LogH3 q11EdgeS004G033082P02LogH2 q11EdgeS004G033082P02LogH3_exact hBridge32
theorem q11EdgeS004G033082P02LogH1_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 1 5 = q11EdgeS004G033082P02LogH1 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH1 = N3.frac (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143) (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH2 = N3.frac (3059348056293616070824557299650982709996850622223011782850977527351942071456) (15090400633933416826898971227363045235001716896035183971977604971690911714455) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15090400633933416826898971227363045235001716896035183971977604971690911714455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (3059348056293616070824557299650982709996850622223011782850977527351942071456 : Int) * (98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255 : Int) = (374969800062589515777848262592782548486879903333775753814505242244518441837140510738936848018395296 : Int) * 6497994810411996978497761 * 15090400633933416826898971227363045235001716896035183971977604971690911714455 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH2) = N3.frac (374969800062589515777848262592782548486879903333775753814505242244518441837140510738936848018395296) (98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255 + (374969800062589515777848262592782548486879903333775753814505242244518441837140510738936848018395296 : Int) * 3) * (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 : Int) = (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143 : Int) * 3 * 98057345006337251892257448325588454672992971094327398972503388124293920385786767783284098822888835255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH2)) = N3.frac (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143) (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143 : Int) * 294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 = (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143 : Int) * 294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH2)) = q11EdgeS004G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 1 4 q11EdgeS004G033082P02LogH2 q11EdgeS004G033082P02LogH1 q11EdgeS004G033082P02LogH2_exact hBridge32
theorem q11EdgeS004G033082P02LogH0_exact : hsum (q11EdgeS004G033082P02LogY ^ 2) 0 6 = q11EdgeS004G033082P02LogH0 := by
  have hBridge1 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt2 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge6 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge8 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P02LogH0 = N3.frac (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276) (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P02LogH1 = N3.frac (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143) (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765) := rfl
  have hInt19 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122565263305432281532641 : Int) * (99182254406525020439590993113366802318453610804328726233946903851027475711298189315500909366944021143 : Int) * (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) = (4052099708854036765731539709717594695755125582076791187891506346141431642288031186389062685814502572795684617379049182876221 : Int) * 6497994810411996978497761 * 294172035019011755676772344976765364018978913282982196917510164372881761157360303349852296468666505765 := rfl
  have hBridge23 : ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH1) = N3.frac (4052099708854036765731539709717594695755125582076791187891506346141431642288031186389062685814502572795684617379049182876221) (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 + (4052099708854036765731539709717594695755125582076791187891506346141431642288031186389062685814502572795684617379049182876221 : Int) * 1) * (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) = (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276 : Int) * 1 * 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH1)) = N3.frac (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276) (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276 : Int) * 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 = (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276 : Int) * 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P02LogY ^ 2) * q11EdgeS004G033082P02LogH1)) = q11EdgeS004G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 0 5 q11EdgeS004G033082P02LogH1 q11EdgeS004G033082P02LogH0 q11EdgeS004G033082P02LogH1_exact hBridge32
theorem q11EdgeS004G033082P02LogP0_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P02LogP0 := by
  have hBridge1 : q11EdgeS004G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P02LogP1_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P02LogP1 := by
  have hBridge1 : q11EdgeS004G033082P02LogP1 = N3.frac (122565263305432281532641) (6497994810411996978497761) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122565263305432281532641 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 1 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP0 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122565263305432281532641 : Int) * 6497994810411996978497761 = (122565263305432281532641 : Int) * 6497994810411996978497761 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP0 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 0 q11EdgeS004G033082P02LogP0 q11EdgeS004G033082P02LogP1 q11EdgeS004G033082P02LogP0_exact hBridge19
theorem q11EdgeS004G033082P02LogP2_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P02LogP2 := by
  have hBridge1 : q11EdgeS004G033082P02LogP2 = N3.frac (15022243769129944922765253101400472451948434881) (42223936556141244556198006659532104539780282013121) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP1 = N3.frac (122565263305432281532641) (6497994810411996978497761) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42223936556141244556198006659532104539780282013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122565263305432281532641 : Int) * (122565263305432281532641 : Int) * (42223936556141244556198006659532104539780282013121 : Int) = (15022243769129944922765253101400472451948434881 : Int) * 6497994810411996978497761 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP1 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (15022243769129944922765253101400472451948434881) (42223936556141244556198006659532104539780282013121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42223936556141244556198006659532104539780282013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42223936556141244556198006659532104539780282013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15022243769129944922765253101400472451948434881 : Int) * 42223936556141244556198006659532104539780282013121 = (15022243769129944922765253101400472451948434881 : Int) * 42223936556141244556198006659532104539780282013121 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP1 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 1 q11EdgeS004G033082P02LogP1 q11EdgeS004G033082P02LogP2 q11EdgeS004G033082P02LogP1_exact hBridge19
theorem q11EdgeS004G033082P02LogP3_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P02LogP3 := by
  have hBridge1 : q11EdgeS004G033082P02LogP3 = N3.frac (1841205263001801168779097340232417650306992556287461110362059864450721) (274370920616971215034526749588419004272758489018821526763229181303471122081) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP2 = N3.frac (15022243769129944922765253101400472451948434881) (42223936556141244556198006659532104539780282013121) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (42223936556141244556198006659532104539780282013121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274370920616971215034526749588419004272758489018821526763229181303471122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15022243769129944922765253101400472451948434881 : Int) * (122565263305432281532641 : Int) * (274370920616971215034526749588419004272758489018821526763229181303471122081 : Int) = (1841205263001801168779097340232417650306992556287461110362059864450721 : Int) * 42223936556141244556198006659532104539780282013121 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP2 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (1841205263001801168779097340232417650306992556287461110362059864450721) (274370920616971215034526749588419004272758489018821526763229181303471122081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274370920616971215034526749588419004272758489018821526763229181303471122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274370920616971215034526749588419004272758489018821526763229181303471122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1841205263001801168779097340232417650306992556287461110362059864450721 : Int) * 274370920616971215034526749588419004272758489018821526763229181303471122081 = (1841205263001801168779097340232417650306992556287461110362059864450721 : Int) * 274370920616971215034526749588419004272758489018821526763229181303471122081 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP2 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 2 q11EdgeS004G033082P02LogP2 q11EdgeS004G033082P02LogP3 q11EdgeS004G033082P02LogP2_exact hBridge19
theorem q11EdgeS004G033082P02LogP4_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P02LogP4 := by
  have hBridge1 : q11EdgeS004G033082P02LogP4 = N3.frac (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161) (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP3 = N3.frac (1841205263001801168779097340232417650306992556287461110362059864450721) (274370920616971215034526749588419004272758489018821526763229181303471122081) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (274370920616971215034526749588419004272758489018821526763229181303471122081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1841205263001801168779097340232417650306992556287461110362059864450721 : Int) * (122565263305432281532641 : Int) * (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 : Int) = (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161 : Int) * 274370920616971215034526749588419004272758489018821526763229181303471122081 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP3 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161) (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161 : Int) * 1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 = (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161 : Int) * 1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP3 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 3 q11EdgeS004G033082P02LogP3 q11EdgeS004G033082P02LogP4 q11EdgeS004G033082P02LogP3_exact hBridge19
theorem q11EdgeS004G033082P02LogP5_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P02LogP5 := by
  have hBridge1 : q11EdgeS004G033082P02LogP5 = N3.frac (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201) (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP4 = N3.frac (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161) (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225667807859163453973663904987394812523606152877075230987864853318333223446715455385497484161 : Int) * (122565263305432281532641 : Int) * (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 : Int) = (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201 : Int) * 1782860818297040943495589969556153721327144928987770890409152511350798552468850323332438160416160641 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP4 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201) (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201 : Int) * 11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 = (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201 : Int) * 11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP4 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 4 q11EdgeS004G033082P02LogP4 q11EdgeS004G033082P02LogP5 q11EdgeS004G033082P02LogP4_exact hBridge19
theorem q11EdgeS004G033082P02LogP6_exact : (q11EdgeS004G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P02LogP6 := by
  have hBridge1 : q11EdgeS004G033082P02LogP6 = N3.frac (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841) (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561) := rfl
  have hBridge2 : q11EdgeS004G033082P02LogP5 = N3.frac (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201) (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801) := rfl
  have hBridge3 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hInt4 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge8 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge10 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge9.trans hBridge8
  have hInt11 : (11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27659034289818069119164458933314418597445071688840286313079310839241607830740705167231575498259497122042366701999201 : Int) * (122565263305432281532641 : Int) * (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 : Int) = (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841 : Int) * 11585020344981058359412273438902750105605529754006832291940258988058776927696691952387430681652894102599888367621451434824801 * 6497994810411996978497761 := rfl
  have hBridge15 : (q11EdgeS004G033082P02LogP5 * (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841) (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841 : Int) * 75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 = (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841 : Int) * 75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 := rfl
  have hBridge19 : (q11EdgeS004G033082P02LogP5 * (q11EdgeS004G033082P02LogY ^ 2)) = q11EdgeS004G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02LogY ^ 2) 5 q11EdgeS004G033082P02LogP5 q11EdgeS004G033082P02LogP6 q11EdgeS004G033082P02LogP5_exact hBridge19
def q11EdgeS004G033082P02LogPositive : QI := ⟨((533027885325 : Rat) / 549755813888), ((1066055770679 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P02LogPositive_exact : logPos q11EdgeS004G033082P02LogArgument q11EdgeS004G033082P02LogK = q11EdgeS004G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P02LogArgument q11EdgeS004G033082P02LogK q11EdgeS004G033082P02LogDown q11EdgeS004G033082P02LogUp q11EdgeS004G033082P02LogY q11EdgeS004G033082P02LogH0 q11EdgeS004G033082P02LogP6 q11EdgeS004G033082P02LogPositive
    q11EdgeS004G033082P02LogDown_exact q11EdgeS004G033082P02LogUp_exact q11EdgeS004G033082P02LogY_exact q11EdgeS004G033082P02LogH0_exact q11EdgeS004G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02LogDown = N3.frac (1449604848655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P02LogUp = N3.frac (90600303041) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G033082P02LogY = N3.frac (350093220879) (2549116476431) := rfl
  have hBridge7 : q11EdgeS004G033082P02LogH0 = N3.frac (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276) (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055) := rfl
  have hBridge8 : q11EdgeS004G033082P02LogP6 = N3.frac (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841) (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1449604848655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1449604848654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2549116476431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2549116476430 rfl
  have hInt15 : (0 : Int) * 2549116476431 ≤ (350093220879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350093220879 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350093220879 : Int) * (641228218682812246533406578849368850504059262052452567244605750689374162665606088567697750176723678215789544836558878098240276 : Int) * (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) = (224489652397169502266506111461423818649259949715835019508036361497368675248365707781338245197131083962149729745844281264335668406881922604 : Int) * 2549116476431 * 637176118973958209767675039139651255808304136470375776056714244343232731023318057381308687490909175642993860219179828915364055 := rfl
  have hBridge21 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0) = N3.frac (224489652397169502266506111461423818649259949715835019508036361497368675248365707781338245197131083962149729745844281264335668406881922604) (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (224489652397169502266506111461423818649259949715835019508036361497368675248365707781338245197131083962149729745844281264335668406881922604 : Int) * (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) = (448979304794339004533012222922847637298519899431670039016072722994737350496731415562676490394262167924299459491688562528671336813763845208 : Int) * 1 * 1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) = N3.frac (448979304794339004533012222922847637298519899431670039016072722994737350496731415562676490394262167924299459491688562528671336813763845208) (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (191895964178522928226440769614273261123094094466899803326288166667127098714980563416248197210759741210768650881357596045148209055864362558352306295875940550147791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350093220879 : Int) * (3390036820505531811871253858659428836921872672702558111250617395582871369940059808202281768198117807647369112839746943366694464127037419841 : Int) * (191895964178522928226440769614273261123094094466899803326288166667127098714980563416248197210759741210768650881357596045148209055864362558352306295875940550147791 : Int) = (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 2549116476431 * 75279402080204320145735352279548533383928697567457303851624420125978179759206878995524578125903042509111474418138965640160224230160013259101205770561 := rfl
  have hBridge31 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) = N3.frac (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239) (191895964178522928226440769614273261123094094466899803326288166667127098714980563416248197210759741210768650881357596045148209055864362558352306295875940550147791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2549116476431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (350093220879 : Int) * (350093220879 : Int) * (6497994810411996978497761 : Int) = (122565263305432281532641 : Int) * 2549116476431 * 2549116476431 := rfl
  have hBridge36 : (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) = N3.frac (122565263305432281532641) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082P02LogY ^ 2) = (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogY) := pow_two q11EdgeS004G033082P02LogY
  have hBridge38 : (q11EdgeS004G033082P02LogY ^ 2) = N3.frac (122565263305432281532641) (6497994810411996978497761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6497994810411996978497761 - (122565263305432281532641 : Int) * 1) * (6497994810411996978497761 : Int) = (6375429547106564696965120 : Int) * 1 * 6497994810411996978497761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2)) = N3.frac (6375429547106564696965120) (6497994810411996978497761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (191895964178522928226440769614273261123094094466899803326288166667127098714980563416248197210759741210768650881357596045148209055864362558352306295875940550147791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6497994810411996978497761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (188276419986350939936588308875173469869483613022784831313934931153702673222633839449328947202020270536430114232358247465198714859838059895073096523153584915742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6375429547106564696965120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 6497994810411996978497761 * (188276419986350939936588308875173469869483613022784831313934931153702673222633839449328947202020270536430114232358247465198714859838059895073096523153584915742720 : Int) = (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 191895964178522928226440769614273261123094094466899803326288166667127098714980563416248197210759741210768650881357596045148209055864362558352306295875940550147791 * (6375429547106564696965120 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))) = N3.frac (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239) (188276419986350939936588308875173469869483613022784831313934931153702673222633839449328947202020270536430114232358247465198714859838059895073096523153584915742720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (188276419986350939936588308875173469869483613022784831313934931153702673222633839449328947202020270536430114232358247465198714859838059895073096523153584915742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * (94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 : Int) = (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 1 * 188276419986350939936588308875173469869483613022784831313934931153702673222633839449328947202020270536430114232358247465198714859838059895073096523153584915742720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2)))) = N3.frac (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239) (94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G033082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G033082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((90600303041 : Int) * 1099511627776 - (1449604848655 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1449604848655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1449604848655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1449604848655 : Int) = (1 : Int) * 1099511627776 * (1449604848655 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) / q11EdgeS004G033082P02LogDown) = N3.frac (1) (1449604848655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((448979304794339004533012222922847637298519899431670039016072722994737350496731415562676490394262167924299459491688562528671336813763845208 : Int) * 94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 - (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705) * (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) = (286243592569464181136054158536056062310754426138401958393236207932280064716871456587243209652975491881350261889678218956993301773842263319717051427464905734851867 : Int) * 1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 * 94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) = N3.frac (286243592569464181136054158536056062310754426138401958393236207932280064716871456587243209652975491881350261889678218956993301773842263319717051427464905734851867) (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((286243592569464181136054158536056062310754426138401958393236207932280064716871456587243209652975491881350261889678218956993301773842263319717051427464905734851867 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960) * (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Int) = (95750005322121646907351734788075502704516566510252815503091659730726467682794840269167798125530901594832011171448934527657368266822428297481336768712766834483257714351051019307 : Int) * 1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogK : Rat) * L2.lo)) = N3.frac (95750005322121646907351734788075502704516566510252815503091659730726467682794840269167798125530901594832011171448934527657368266822428297481336768712766834483257714351051019307) (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((448979304794339004533012222922847637298519899431670039016072722994737350496731415562676490394262167924299459491688562528671336813763845208 : Int) * 94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 + (1186828909389186025054803951450336466640471240070770750710395450796913905465470679423431806985578335464753630164647801574541268921733453340293470060239 : Int) * 1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705) * (207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992 : Int) = (57248718519114883428523250217452349848532365680898465134958632889581752926880712501496712920058198327006597053980559764123110681696434247199037480190272415235425 : Int) * 1624236143264875994732020562894697822944228463148966459476188550159668193065949707330057472456355724159715397753682626849482228401192087705 * 94138209993175469968294154437586734934741806511392415656967465576851336611316919724664473601010135268215057116179123732599357429919029947536548261576792457871360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) = N3.frac (57248718519114883428523250217452349848532365680898465134958632889581752926880712501496712920058198327006597053980559764123110681696434247199037480190272415235425) (207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1449604848655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((57248718519114883428523250217452349848532365680898465134958632889581752926880712501496712920058198327006597053980559764123110681696434247199037480190272415235425 : Int) * 1449604848655 + (1 : Int) * 207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992) * (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) = (286243592596288763752925761544899585694668969600406346506145704824961041279642902587348362599821320551205833256857896391331170560060477558992058813083912598614757 : Int) * 207104061984986033930247139762690816856431974325063314445328424269072940544897223394261841922222297590073125655594072211718586345821865884580406175468943407316992 * 1449604848655 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) / q11EdgeS004G033082P02LogDown)) = N3.frac (286243592596288763752925761544899585694668969600406346506145704824961041279642902587348362599821320551205833256857896391331170560060477558992058813083912598614757) (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((286243592596288763752925761544899585694668969600406346506145704824961041279642902587348362599821320551205833256857896391331170560060477558992058813083912598614757 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960) * (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Int) = (95750005324679838456453289975183395079848996316086426247300153608548036470846263162830300190194818639168986324112240661145854977799618753903532233547754111818023342295744080853 : Int) * 1035520309924930169651235698813454084282159871625316572226642121345364702724486116971309209611111487950365628277970361058592931729109329422902030877344717036584960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) / q11EdgeS004G033082P02LogDown)) + ((q11EdgeS004G033082P02LogK : Rat) * L2.hi)) = N3.frac (95750005324679838456453289975183395079848996316086426247300153608548036470846263162830300190194818639168986324112240661145854977799618753903532233547754111818023342295744080853) (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1066055770650 : Int) * 98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 ≤ (95750005322121646907351734788075502704516566510252815503091659730726467682794840269167798125530901594832011171448934527657368266822428297481336768712766834483257714351051019307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18374671550757023245309665073516588811125519923984295734527773896725805022211408482921395537467092699792952154695807920266446018447410562914965372499594925433341734663573471232 rfl
  have hInt114 : (95750005322121646907351734788075502704516566510252815503091659730726467682794840269167798125530901594832011171448934527657368266822428297481336768712766834483257714351051019307 : Int) * 1099511627776 < ((1066055770650 : Int)+1) * 98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80380240818487568434381239430635144995690568907470608080421464055064499421575795970671783174530081367739170293078159923608764908477230991240578038502060370566658265336426528767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogK : Rat) * L2.lo))) = N3.frac (1066055770650) 1099511627776 := root129_rdn_cert (1066055770650 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1066055770679 : Int)-1) * 98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 < (95750005324679838456453289975183395079848996316086426247300153608548036470846263162830300190194818639168986324112240661145854977799618753903532233547754111818023342295744080853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65998479527366430324059334295647087153648002619490857244872674278972805599979483273896631392724531577791352114755477233235666412497975682921578403051753094357603135798984572927 rfl
  have hInt118 : (95750005324679838456453289975183395079848996316086426247300153608548036470846263162830300190194818639168986324112240661145854977799618753903532233547754111818023342295744080853 : Int) * 1099511627776 ≤ (1066055770679 : Int) * 98754912369244591679690904504151733806816088831454903814949237951790304443787204453593178711997174067532122447773967843875210926924641554155543411001655296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32756432841878161355631570208504646653168086211964046570076563672817498843807721179696547319272642489740770333018490610639544514426665871233965007949902201642396864201015427072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) / q11EdgeS004G033082P02LogDown)) + ((q11EdgeS004G033082P02LogK : Rat) * L2.hi))) = N3.frac (1066055770679) 1099511627776 := root129_rup_cert (1066055770679 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082P02LogPositive.lo = N3.frac (533027885325) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G033082P02LogPositive.hi = N3.frac (1066055770679) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1066055770650 : Int) * 549755813888 = (533027885325 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogK : Rat) * L2.lo))) = q11EdgeS004G033082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1066055770679 : Int) * 1099511627776 = (1066055770679 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P02LogY * q11EdgeS004G033082P02LogP6) / ((1 : Rat) - (q11EdgeS004G033082P02LogY ^ 2))))) + ((q11EdgeS004G033082P02LogUp - q11EdgeS004G033082P02LogDown) / q11EdgeS004G033082P02LogDown)) + ((q11EdgeS004G033082P02LogK : Rat) * L2.hi))) = q11EdgeS004G033082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082P02LogValue : QI := ⟨((533027885325 : Rat) / 549755813888), ((1066055770679 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P02LogValue_exact : logI q11EdgeS004G033082P02LogArgument = q11EdgeS004G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P02LogArgument q11EdgeS004G033082P02LogK q11EdgeS004G033082P02LogPositive q11EdgeS004G033082P02LogValue q11EdgeS004G033082P02LogK_exact q11EdgeS004G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02LogArgument = N3.frac (443132786495245908939425272853641757285561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (443132786495245908939425272853641757285561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443132786495245908939425272853641757285560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P02LogPositive.lo = N3.frac (533027885325) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P02LogPositive.hi = N3.frac (1066055770679) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082P02LogValue.lo = N3.frac (533027885325) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P02LogValue.hi = N3.frac (1066055770679) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (533027885325 : Int) * 549755813888 = (533027885325 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P02LogPositive.lo = q11EdgeS004G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1066055770679 : Int) * 1099511627776 = (1066055770679 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082P02LogPositive.hi = q11EdgeS004G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P02AtanMagnitude : Rat := ((532390372871351154581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P02AtanReduced : Rat := ((399616412787500000000 : Rat) / 532390372871351154581)
def q11EdgeS004G033082P02AtanRatio : Rat := ((1294532535946536257 : Rat) / 3328410729847904618324)
def q11EdgeS004G033082P02AtanDown : Rat := ((427637599 : Rat) / 1099511627776)
def q11EdgeS004G033082P02AtanUp : Rat := ((13363675 : Rat) / 34359738368)
def q11EdgeS004G033082P02AtanIndex : Nat := 3
theorem q11EdgeS004G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P02AtanArgument = q11EdgeS004G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P02AtanArgument = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (532390372871351154581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532390372871351154581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P02AtanMagnitude = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (532390372871351154581 : Int) * 399616412787500000000 = (532390372871351154581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P02AtanArgument = q11EdgeS004G033082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P02AtanMagnitude = q11EdgeS004G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P02AtanMagnitude = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (532390372871351154581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132773960083851154580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (532390372871351154581 : Int) = (399616412787500000000 : Int) * 1 * (532390372871351154581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082P02AtanMagnitude) = N3.frac (399616412787500000000) (532390372871351154581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082P02AtanReduced = N3.frac (399616412787500000000) (532390372871351154581) := rfl
  have hInt14 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 532390372871351154581 = (399616412787500000000 : Int) * 532390372871351154581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082P02AtanMagnitude) = q11EdgeS004G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082P02AtanIndex_exact : atIdx q11EdgeS004G033082P02AtanReduced = q11EdgeS004G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P02AtanReduced = N3.frac (399616412787500000000) (532390372871351154581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (532390372871351154581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532390372871351154580 rfl
  have hInt12 : (1 : Int) * 532390372871351154581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2664540929428648845419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (532390372871351154581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532390372871351154580 rfl
  have hInt24 : (3 : Int) * 532390372871351154581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599760183685946536257 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (532390372871351154581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532390372871351154580 rfl
  have hInt36 : (5 : Int) * 532390372871351154581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534979437943244227095 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P02AtanIndex]
theorem q11EdgeS004G033082P02AtanRatio_exact : (q11EdgeS004G033082P02AtanReduced - (q11EdgeS004G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P02AtanReduced * ((q11EdgeS004G033082P02AtanIndex : Rat) / 4)) = q11EdgeS004G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P02AtanReduced = N3.frac (399616412787500000000) (532390372871351154581) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2129561491485404618324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (3 : Int) * 532390372871351154581) * (2129561491485404618324 : Int) = (1294532535946536257 : Int) * 532390372871351154581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P02AtanReduced - ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1294532535946536257) (2129561491485404618324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (3 : Int) * (532390372871351154581 : Int) = (299712309590625000000 : Int) * 532390372871351154581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P02AtanReduced * ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (299712309590625000000) (532390372871351154581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 532390372871351154581 + (299712309590625000000 : Int) * 1) * (532390372871351154581 : Int) = (832102682461976154581 : Int) * 1 * 532390372871351154581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P02AtanReduced * ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (832102682461976154581) (532390372871351154581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2129561491485404618324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (532390372871351154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3328410729847904618324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832102682461976154581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1294532535946536257 : Int) * 532390372871351154581 * (3328410729847904618324 : Int) = (1294532535946536257 : Int) * 2129561491485404618324 * (832102682461976154581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P02AtanReduced - ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P02AtanReduced * ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1294532535946536257) (3328410729847904618324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P02AtanRatio = N3.frac (1294532535946536257) (3328410729847904618324) := rfl
  have hInt35 : (3328410729847904618324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3328410729847904618324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1294532535946536257 : Int) * 3328410729847904618324 = (1294532535946536257 : Int) * 3328410729847904618324 := rfl
  have hBridge38 : ((q11EdgeS004G033082P02AtanReduced - ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P02AtanReduced * ((q11EdgeS004G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P02AtanDown_exact : rdn q11EdgeS004G033082P02AtanRatio = q11EdgeS004G033082P02AtanDown := by
  have hBridge1 : q11EdgeS004G033082P02AtanRatio = N3.frac (1294532535946536257) (3328410729847904618324) := rfl
  have hInt2 : 0 < (3328410729847904618324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (427637599 : Int) * 3328410729847904618324 ≤ (1294532535946536257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2809573746681985510356 rfl
  have hInt4 : (1294532535946536257 : Int) * 1099511627776 < ((427637599 : Int)+1) * 3328410729847904618324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518836983165919107967 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P02AtanRatio) = N3.frac (427637599) 1099511627776 := root129_rdn_cert (427637599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (427637599 : Int) * 1099511627776 = (427637599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P02AtanRatio) = q11EdgeS004G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P02AtanUp_exact : rup q11EdgeS004G033082P02AtanRatio = q11EdgeS004G033082P02AtanUp := by
  have hBridge1 : q11EdgeS004G033082P02AtanRatio = N3.frac (1294532535946536257) (3328410729847904618324) := rfl
  have hInt2 : 0 < (3328410729847904618324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((427637600 : Int)-1) * 3328410729847904618324 < (1294532535946536257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2809573746681985510355 rfl
  have hInt4 : (1294532535946536257 : Int) * 1099511627776 ≤ (427637600 : Int) * 3328410729847904618324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518836983165919107968 rfl
  have hBridge5 : (rup q11EdgeS004G033082P02AtanRatio) = N3.frac (427637600) 1099511627776 := root129_rup_cert (427637600 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P02AtanUp = N3.frac (13363675) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (427637600 : Int) * 34359738368 = (13363675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P02AtanRatio) = q11EdgeS004G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P02AtanH0 : Rat := ((8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G033082P02AtanH1 : Rat := ((2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G033082P02AtanH2 : Rat := ((1224424883592524657888556061244660002926106973534634870722305081430795593093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082P02AtanH3 : Rat := ((144688645072524581941348672844264589454101390374335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082P02AtanH4 : Rat := ((13298182369895676215404727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P02AtanP1 : Rat := ((182873916078484801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082P02AtanP2 : Rat := ((33442869181880701816861295988009601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082P02AtanP3 : Rat := ((6115828452190997118686679713999102040688547920574401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082P02AtanP4 : Rat := ((1118425499116386002059298319188473249368262532431232266749561668179201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082P02AtanP5 : Rat := ((204530850865447450695643179053023663954360499892267905899670244184041340985388622824001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082P02AtanP6 : Rat := ((37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082P02AtanH6_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 6 0 = q11EdgeS004G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P02AtanH5_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 5 1 = q11EdgeS004G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-182873916078484801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH6)) = q11EdgeS004G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 5 0 q11EdgeS004G033082P02AtanH6 q11EdgeS004G033082P02AtanH5 q11EdgeS004G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1604a44b20e3d9af : q11EdgeS004G033082P02AtanH4 = N3.frac (13298182369895676215404727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanH4_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 4 2 = q11EdgeS004G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH4 = N3.frac (13298182369895676215404727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1604a44b20e3d9af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-182873916078484801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-182873916078484801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH5) = N3.frac (-182873916078484801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-182873916078484801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298182369895676215404727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH5)) = N3.frac (13298182369895676215404727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298182369895676215404727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298182369895676215404727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH5)) = q11EdgeS004G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 4 1 q11EdgeS004G033082P02AtanH5 q11EdgeS004G033082P02AtanH4 q11EdgeS004G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9476ca0d7d35d50 : q11EdgeS004G033082P02AtanH3 = N3.frac (144688645072524581941348672844264589454101390374335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanH3_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 3 3 = q11EdgeS004G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH3 = N3.frac (144688645072524581941348672844264589454101390374335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9476ca0d7d35d50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH4 = N3.frac (13298182369895676215404727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1604a44b20e3d9af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-182873916078484801 : Int) * (13298182369895676215404727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2431890686708688017942092489927405133054327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH4) = N3.frac (-2431890686708688017942092489927405133054327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2431890686708688017942092489927405133054327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688645072524581941348672844264589454101390374335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH4)) = N3.frac (144688645072524581941348672844264589454101390374335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688645072524581941348672844264589454101390374335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688645072524581941348672844264589454101390374335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH4)) = q11EdgeS004G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 3 2 q11EdgeS004G033082P02AtanH4 q11EdgeS004G033082P02AtanH3 q11EdgeS004G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9bcad317b2e839ec : q11EdgeS004G033082P02AtanH2 = N3.frac (1224424883592524657888556061244660002926106973534634870722305081430795593093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanH2_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 2 4 = q11EdgeS004G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH2 = N3.frac (1224424883592524657888556061244660002926106973534634870722305081430795593093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bcad317b2e839ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH3 = N3.frac (144688645072524581941348672844264589454101390374335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9476ca0d7d35d50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-182873916078484801 : Int) * (144688645072524581941348672844264589454101390374335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26459779136502533821354036505708467873400033813451193603212997982335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH3) = N3.frac (-26459779136502533821354036505708467873400033813451193603212997982335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26459779136502533821354036505708467873400033813451193603212997982335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424883592524657888556061244660002926106973534634870722305081430795593093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH3)) = N3.frac (1224424883592524657888556061244660002926106973534634870722305081430795593093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424883592524657888556061244660002926106973534634870722305081430795593093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424883592524657888556061244660002926106973534634870722305081430795593093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH3)) = q11EdgeS004G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 2 3 q11EdgeS004G033082P02AtanH3 q11EdgeS004G033082P02AtanH2 q11EdgeS004G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_120ec542298d4d7f : q11EdgeS004G033082P02AtanH1 = N3.frac (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanH1_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 1 5 = q11EdgeS004G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH1 = N3.frac (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_120ec542298d4d7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH2 = N3.frac (1224424883592524657888556061244660002926106973534634870722305081430795593093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bcad317b2e839ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-182873916078484801 : Int) * (1224424883592524657888556061244660002926106973534634870722305081430795593093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-223915373406507875842848001367323211467799593527501963961719763224249313681844249583581079493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH2) = N3.frac (-223915373406507875842848001367323211467799593527501963961719763224249313681844249583581079493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-223915373406507875842848001367323211467799593527501963961719763224249313681844249583581079493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH2)) = N3.frac (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH2)) = q11EdgeS004G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 1 4 q11EdgeS004G033082P02AtanH2 q11EdgeS004G033082P02AtanH1 q11EdgeS004G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43ebaf08c6105765 : q11EdgeS004G033082P02AtanH0 = N3.frac (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanH0_exact : hsum (-q11EdgeS004G033082P02AtanDown ^ 2) 0 6 = q11EdgeS004G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge8 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (-182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P02AtanH0 = N3.frac (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43ebaf08c6105765
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P02AtanH1 = N3.frac (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_120ec542298d4d7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-182873916078484801 : Int) * (2467064802573277738658374227777831325042912255522340421786869095314900559027326153432271626830665787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-451161801665969267108149472463540500648737995969322303252388507897811603738756287397424799888441826965662956990203387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH1) = N3.frac (-451161801665969267108149472463540500648737995969322303252388507897811603738756287397424799888441826965662956990203387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-451161801665969267108149472463540500648737995969322303252388507897811603738756287397424799888441826965662956990203387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH1)) = N3.frac (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P02AtanDown ^ 2)) * q11EdgeS004G033082P02AtanH1)) = q11EdgeS004G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P02AtanDown ^ 2) 0 5 q11EdgeS004G033082P02AtanH1 q11EdgeS004G033082P02AtanH0 q11EdgeS004G033082P02AtanH1_exact hBridge33
theorem q11EdgeS004G033082P02AtanP0_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41b5e5c799481751 : q11EdgeS004G033082P02AtanP1 = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP1_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP1 = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41b5e5c799481751
  have hBridge2 : q11EdgeS004G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP0 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182873916078484801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (182873916078484801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP0 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 0 q11EdgeS004G033082P02AtanP0 q11EdgeS004G033082P02AtanP1 q11EdgeS004G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_416bf2c52eca5633 : q11EdgeS004G033082P02AtanP2 = N3.frac (33442869181880701816861295988009601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP2_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP2 = N3.frac (33442869181880701816861295988009601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_416bf2c52eca5633
  have hBridge2 : q11EdgeS004G033082P02AtanP1 = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41b5e5c799481751
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182873916078484801 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33442869181880701816861295988009601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP1 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (33442869181880701816861295988009601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33442869181880701816861295988009601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33442869181880701816861295988009601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP1 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 1 q11EdgeS004G033082P02AtanP1 q11EdgeS004G033082P02AtanP2 q11EdgeS004G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2be72d59c55d59e2 : q11EdgeS004G033082P02AtanP3 = N3.frac (6115828452190997118686679713999102040688547920574401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP3_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP3 = N3.frac (6115828452190997118686679713999102040688547920574401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2be72d59c55d59e2
  have hBridge2 : q11EdgeS004G033082P02AtanP2 = N3.frac (33442869181880701816861295988009601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_416bf2c52eca5633
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33442869181880701816861295988009601 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6115828452190997118686679713999102040688547920574401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP2 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (6115828452190997118686679713999102040688547920574401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6115828452190997118686679713999102040688547920574401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6115828452190997118686679713999102040688547920574401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP2 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 2 q11EdgeS004G033082P02AtanP2 q11EdgeS004G033082P02AtanP3 q11EdgeS004G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3889ba769447c533 : q11EdgeS004G033082P02AtanP4 = N3.frac (1118425499116386002059298319188473249368262532431232266749561668179201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP4_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP4 = N3.frac (1118425499116386002059298319188473249368262532431232266749561668179201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3889ba769447c533
  have hBridge2 : q11EdgeS004G033082P02AtanP3 = N3.frac (6115828452190997118686679713999102040688547920574401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2be72d59c55d59e2
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6115828452190997118686679713999102040688547920574401 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1118425499116386002059298319188473249368262532431232266749561668179201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP3 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (1118425499116386002059298319188473249368262532431232266749561668179201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1118425499116386002059298319188473249368262532431232266749561668179201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1118425499116386002059298319188473249368262532431232266749561668179201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP3 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 3 q11EdgeS004G033082P02AtanP3 q11EdgeS004G033082P02AtanP4 q11EdgeS004G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1760b572d4d66d9 : q11EdgeS004G033082P02AtanP5 = N3.frac (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP5_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP5 = N3.frac (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1760b572d4d66d9
  have hBridge2 : q11EdgeS004G033082P02AtanP4 = N3.frac (1118425499116386002059298319188473249368262532431232266749561668179201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3889ba769447c533
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1118425499116386002059298319188473249368262532431232266749561668179201 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP4 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP4 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 4 q11EdgeS004G033082P02AtanP4 q11EdgeS004G033082P02AtanP5 q11EdgeS004G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e50eec31d768a05d : q11EdgeS004G033082P02AtanP6 = N3.frac (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanP6_exact : (q11EdgeS004G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P02AtanP6 = N3.frac (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e50eec31d768a05d
  have hBridge2 : q11EdgeS004G033082P02AtanP5 = N3.frac (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1760b572d4d66d9
  have hBridge3 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (427637599 : Int) * (427637599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182873916078484801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P02AtanDown ^ 2) = (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanDown) := pow_two q11EdgeS004G033082P02AtanDown
  have hBridge10 : (q11EdgeS004G033082P02AtanDown ^ 2) = N3.frac (182873916078484801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204530850865447450695643179053023663954360499892267905899670244184041340985388622824001 : Int) * (182873916078484801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P02AtanP5 * (q11EdgeS004G033082P02AtanDown ^ 2)) = N3.frac (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P02AtanP5 * (q11EdgeS004G033082P02AtanDown ^ 2)) = q11EdgeS004G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P02AtanDown ^ 2) 5 q11EdgeS004G033082P02AtanP5 q11EdgeS004G033082P02AtanP6 q11EdgeS004G033082P02AtanP5_exact hBridge19
def q11EdgeS004G033082P02AtanSeries : QI := ⟨((60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401 : Rat) / (45045 * 2 ^ 520)), ((60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G033082P02AtanShifted : QI := ⟨((9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P02AtanPositive : QI := ⟨((13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P02AtanValue : QI := ⟨((1019144236995 : Rat) / 1099511627776), ((1019144236997 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6505b105d99e6ec0 : q11EdgeS004G033082P02AtanSeries.lo = N3.frac (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9868a971f34a80fa : q11EdgeS004G033082P02AtanSeries.hi = N3.frac (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanSeries_exact : atser q11EdgeS004G033082P02AtanRatio = q11EdgeS004G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P02AtanRatio q11EdgeS004G033082P02AtanDown q11EdgeS004G033082P02AtanUp q11EdgeS004G033082P02AtanH0 q11EdgeS004G033082P02AtanP6 q11EdgeS004G033082P02AtanSeries
    q11EdgeS004G033082P02AtanDown_exact q11EdgeS004G033082P02AtanUp_exact q11EdgeS004G033082P02AtanH0_exact q11EdgeS004G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02AtanDown = N3.frac (427637599) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P02AtanUp = N3.frac (13363675) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G033082P02AtanH0 = N3.frac (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43ebaf08c6105765
  have hBridge7 : q11EdgeS004G033082P02AtanP6 = N3.frac (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e50eec31d768a05d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (427637599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427637599 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (427637599 : Int) * (8947495376409336597188492822840963681011929923415263502635931418024836112476751000635433751690877697483577525222613074344453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (3826285439831289943604517221188442067394143602805557164219559882732806237508051741232584363896649128754525434816560195618670379888347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) = N3.frac (3826285439831289943604517221188442067394143602805557164219559882732806237508051741232584363896649128754525434816560195618670379888347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (427637599 : Int) * (37403357656628927529464513235920475542985880604765466989297368695834209812295208260683411627921776508801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) = N3.frac (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat)) = N3.frac (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((3826285439831289943604517221188442067394143602805557164219559882732806237508051741232584363896649128754525434816560195618670379888347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) - ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat))) = N3.frac (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((3826285439831289943604517221188442067394143602805557164219559882732806237508051741232584363896649128754525434816560195618670379888347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15995082062819061002645206195912752716140703272722572261416885446104302786192163539803620247693149866038262008799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (60134038398558333026640136312378815359615775676139186315997785876334670000486326285003025453987346547354752022287207350949419172760664683183059161882207792471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) + ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat))) = N3.frac (60134038398558333026640136312378815359615775676139186315997785876334670000486326285003025453987346547354752022287207350949419172760664683183059161882207792471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13363675 : Int) * 1099511627776 - (427637599 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G033082P02AtanUp - q11EdgeS004G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((60134038398558333026640136312378815359615775676139186315997785876334670000486326285003025453987346547354752022287207350949419172760664683183059161882207792471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) + ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P02AtanUp - q11EdgeS004G033082P02AtanDown)) = N3.frac (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P02AtanSeries.lo = N3.frac (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6505b105d99e6ec0
  have hBridge52 : q11EdgeS004G033082P02AtanSeries.hi = N3.frac (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9868a971f34a80fa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) - ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat))) = q11EdgeS004G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanH0) + ((q11EdgeS004G033082P02AtanDown * q11EdgeS004G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P02AtanUp - q11EdgeS004G033082P02AtanDown)) = q11EdgeS004G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc6e66fb6b51de22 : q11EdgeS004G033082P02AtanShifted.lo = N3.frac (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32407bd630fabcc5 : q11EdgeS004G033082P02AtanShifted.hi = N3.frac (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanShifted_exact : atanS q11EdgeS004G033082P02AtanReduced = q11EdgeS004G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P02AtanReduced q11EdgeS004G033082P02AtanRatio q11EdgeS004G033082P02AtanIndex q11EdgeS004G033082P02AtanSeries q11EdgeS004G033082P02AtanShifted
    q11EdgeS004G033082P02AtanIndex_exact q11EdgeS004G033082P02AtanRatio_exact q11EdgeS004G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P02AtanSeries.lo = N3.frac (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6505b105d99e6ec0
  have hBridge9 : q11EdgeS004G033082P02AtanSeries.hi = N3.frac (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9868a971f34a80fa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (60134038398558333026640136312378815359615664830220490979905037545055732325110003429929345486561574928338610519468899039256088333672348169654487516726486815401 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P02AtanSeries.lo) = N3.frac (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (60134038539177496475624006374962862575648951918584789652341411366785395246811196260139367812306534959849747863181611463313180501086118747656599973504048770391 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P02AtanSeries.hi) = N3.frac (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P02AtanShifted.lo = N3.frac (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc6e66fb6b51de22
  have hBridge21 : q11EdgeS004G033082P02AtanShifted.hi = N3.frac (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32407bd630fabcc5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P02AtanSeries.lo) = q11EdgeS004G033082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P02AtanSeries.hi) = q11EdgeS004G033082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eb92be55dc77ea14 : q11EdgeS004G033082P02AtanPositive.lo = N3.frac (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48b18c7b13faab83 : q11EdgeS004G033082P02AtanPositive.hi = N3.frac (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P02AtanPositive_exact : atanP q11EdgeS004G033082P02AtanMagnitude = q11EdgeS004G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P02AtanMagnitude q11EdgeS004G033082P02AtanReduced q11EdgeS004G033082P02AtanShifted q11EdgeS004G033082P02AtanPositive
    q11EdgeS004G033082P02AtanReduced_exact q11EdgeS004G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02AtanMagnitude = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (532390372871351154581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132773960083851154580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082P02AtanShifted.lo = N3.frac (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc6e66fb6b51de22
  have hBridge24 : q11EdgeS004G033082P02AtanShifted.hi = N3.frac (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32407bd630fabcc5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9494150951621393091832702973685069666991123741736600767298082526606482729097216562900657121231123827690009077471610201326500336470858778055976717761006560895515004033093232551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P02AtanShifted.hi) = N3.frac (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9494150951607982603360375142858989754374230626899366749219432316190718181844104914714000510868706733605704126104183298303874103528208135832318805274787042227792426122461419609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P02AtanShifted.lo) = N3.frac (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082P02AtanPositive.lo = N3.frac (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb92be55dc77ea14
  have hBridge46 : q11EdgeS004G033082P02AtanPositive.hi = N3.frac (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b18c7b13faab83
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P02AtanShifted.hi) = q11EdgeS004G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P02AtanShifted.lo) = q11EdgeS004G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082P02AtanValue_exact : atanI q11EdgeS004G033082P02AtanArgument = q11EdgeS004G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P02AtanArgument q11EdgeS004G033082P02AtanMagnitude q11EdgeS004G033082P02AtanPositive q11EdgeS004G033082P02AtanValue
    q11EdgeS004G033082P02AtanMagnitude_exact q11EdgeS004G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02AtanArgument = N3.frac (532390372871351154581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (532390372871351154581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532390372871351154581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P02AtanPositive.lo = N3.frac (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb92be55dc77ea14
  have hBridge10 : q11EdgeS004G033082P02AtanPositive.hi = N3.frac (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b18c7b13faab83
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1019144236995 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6138636410366752240145696572827310945993627621016315964301159484876170240114118760935608472003769881212317203128214258614008736269715962679917394089268817743018649228970819584 rfl
  have hInt13 : (13667222026839103838140265654180328789938309072195325790589699800066134425087485089707948826468763523796667748526242893083728878988873317351127054217608383247969915699052779609 : Int) * 1099511627776 < ((1019144236995 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8606351582901418813328716416532609435166236475384669379926326482712864445790737771536081658878265394673851865524380081247010395841224790328800958437075374256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P02AtanPositive.lo) = N3.frac (1019144236995) 1099511627776 := root129_rdn_cert (1019144236995 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1019144236997 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6138636507640466740240871483403661966813857168827238144799794494317007240306400099734595199012086939122124805705158827760531179914649362164473472170350561577612876039151681535 rfl
  have hInt17 : (13667222026852514326686318424972749557822574251979359410574149330963903899061734167732550610260704900543331150548079972485785957274786931274090062364382605680736085372316313511 : Int) * 1099511627776 ≤ (1019144236997 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8606351485627704313233541505956258414346006927573747199427691473272027445598456432737094931869948336764044262947435512100487952196291390844244880355993630422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G033082P02AtanPositive.hi) = N3.frac (1019144236997) 1099511627776 := root129_rup_cert (1019144236997 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P02AtanValue.lo = N3.frac (1019144236995) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082P02AtanValue.hi = N3.frac (1019144236997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1019144236995 : Int) * 1099511627776 = (1019144236995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P02AtanPositive.lo) = q11EdgeS004G033082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1019144236997 : Int) * 1099511627776 = (1019144236997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P02AtanPositive.hi) = q11EdgeS004G033082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P02 : EV := ⟨⟨((257780729417 : Rat) / 1099511627776), ((257780729439 : Rat) / 1099511627776)⟩, ⟨((533027885325 : Rat) / 1099511627776), ((1066055770679 : Rat) / 2199023255552)⟩, ⟨((1019144236995 : Rat) / 1099511627776), ((1019144236997 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082P02AtU_exact : edge q11EdgeS004G033082P02U q11EdgeS004G033082Y = q11EdgeS004G033082P02 := by
  refine q11Edge082_exact q11EdgeS004G033082P02U q11EdgeS004G033082Y q11EdgeS004G033082P02LogArgument q11EdgeS004G033082P02AtanArgument q11EdgeS004G033082P02LogValue q11EdgeS004G033082P02AtanValue q11EdgeS004G033082P02
    q11EdgeS004G033082P02LogArgument_exact q11EdgeS004G033082P02AtanArgument_exact q11EdgeS004G033082P02LogValue_exact q11EdgeS004G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P02U = N3.frac (532390372871351154581) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (532390372871351154581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532390372871351154581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P02LogValue.lo = N3.frac (533027885325) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P02LogValue.hi = N3.frac (1066055770679) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (533027885325 : Int) * (1099511627776 : Int) = (533027885325 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) = N3.frac (533027885325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1066055770679 : Int) * (2199023255552 : Int) = (1066055770679 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) = N3.frac (1066055770679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P02AtanValue.lo = N3.frac (1019144236995) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082P02AtanValue.hi = N3.frac (1019144236997) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((533027885325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-566483742451 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-566483742451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (532390372871351154581 : Int) * (-566483742451 : Int) * (450740796106178254368113950720000 : Int) = (-301590490869046344808044692818031 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (-301590490869046344808044692818031) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (1019144236995 : Int) * (2817129975663614089800712192 : Int) = (2545417275631222803584765625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.lo) = N3.frac (2545417275631222803584765625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-301590490869046344808044692818031 : Int) * 2817129975663614089800712192 + (2545417275631222803584765625 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (105676273231949303765517807181969 : Int) * 450740796106178254368113950720000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.lo)) = N3.frac (105676273231949303765517807181969) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1066055770679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1132967484873 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1132967484873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (532390372871351154581 : Int) * (-1132967484873 : Int) * (901481592212356508736227901440000 : Int) = (-603180981722653368802820202153213 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (-603180981722653368802820202153213) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (1019144236997 : Int) * (2817129975663614089800712192 : Int) = (2545417275636218008744609375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.hi) = N3.frac (2545417275636218008744609375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-603180981722653368802820202153213 : Int) * 2817129975663614089800712192 + (2545417275636218008744609375 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (211352546480936393995454797846787 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.hi)) = N3.frac (211352546480936393995454797846787) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (257780729417 : Int) * 450740796106178254368113950720000 ≤ (105676273231949303765517807181969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312011601498189750985646296530944 rfl
  have hInt80 : (105676273231949303765517807181969 : Int) * 1099511627776 < ((257780729417 : Int)+1) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138729194607988503382467654189055 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.lo))) = N3.frac (257780729417) 1099511627776 := root129_rdn_cert (257780729417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((257780729439 : Int)-1) * 901481592212356508736227901440000 < (211352546480936393995454797846787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426154095730329156138623630835711 rfl
  have hInt84 : (211352546480936393995454797846787 : Int) * 1099511627776 ≤ (257780729439 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475327496482027352597604270604288 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.hi))) = N3.frac (257780729439) 1099511627776 := root129_rup_cert (257780729439 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P02.g.lo = N3.frac (257780729417) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (257780729417 : Int) * 1099511627776 = (257780729417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.lo))) = q11EdgeS004G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P02.g.hi = N3.frac (257780729439) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257780729439 : Int) * 1099511627776 = (257780729439 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P02AtanValue.hi))) = q11EdgeS004G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P02.l.lo = N3.frac (533027885325) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (533027885325 : Int) * 1099511627776 = (533027885325 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.lo) = q11EdgeS004G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P02.l.hi = N3.frac (1066055770679) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1066055770679 : Int) * 2199023255552 = (1066055770679 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P02LogValue.hi) = q11EdgeS004G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P02.a.lo = N3.frac (1019144236995) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1019144236995 : Int) * 1099511627776 = (1019144236995 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082P02AtanValue.lo = q11EdgeS004G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P02.a.hi = N3.frac (1019144236997) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1019144236997 : Int) * 1099511627776 = (1019144236997 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082P02AtanValue.hi = q11EdgeS004G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P02_exact : edge (q11EdgeS004G033082X - pinnedEdge 2) q11EdgeS004G033082Y = q11EdgeS004G033082P02 := by
  rw [q11EdgeS004G033082P02U_exact]
  exact q11EdgeS004G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
