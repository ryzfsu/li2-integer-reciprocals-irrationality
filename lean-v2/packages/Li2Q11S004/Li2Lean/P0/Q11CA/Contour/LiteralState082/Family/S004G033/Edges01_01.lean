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
def q11EdgeS004G033082P01U : Rat := ((291816834306393130103 : Rat) / 204973182965740422500)
def q11EdgeS004G033082P01LogArgument : Rat := ((125080384126892300845930920478313884790609 : Rat) / 42014005735106899704353353650478506250000)
def q11EdgeS004G033082P01AtanArgument : Rat := ((291816834306393130103 : Rat) / 199808206393750000000)
theorem q11EdgeS004G033082P01U_exact : q11EdgeS004G033082X - pinnedEdge 1 = q11EdgeS004G033082P01U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (12 : Int) * 409946365931480845000) * (204973182965740422500 : Int) = (291816834306393130103 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 1) = N3.frac (291816834306393130103) (204973182965740422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P01U = N3.frac (291816834306393130103) (204973182965740422500) := rfl
  have hInt9 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (291816834306393130103 : Int) * 204973182965740422500 = (291816834306393130103 : Int) * 204973182965740422500 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 1) = q11EdgeS004G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P01LogArgument_exact : q11EdgeS004G033082P01U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P01LogArgument := by
  have hBridge1 : q11EdgeS004G033082P01U = N3.frac (291816834306393130103) (204973182965740422500) := rfl
  have hInt2 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (291816834306393130103 : Int) * (291816834306393130103 : Int) * (42014005735106899704353353650478506250000 : Int) = (85157064784604902465891857978313884790609 : Int) * 204973182965740422500 * 204973182965740422500 := rfl
  have hBridge6 : (q11EdgeS004G033082P01U * q11EdgeS004G033082P01U) = N3.frac (85157064784604902465891857978313884790609) (42014005735106899704353353650478506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01U ^ 2) = (q11EdgeS004G033082P01U * q11EdgeS004G033082P01U) := pow_two q11EdgeS004G033082P01U
  have hBridge8 : (q11EdgeS004G033082P01U ^ 2) = N3.frac (85157064784604902465891857978313884790609) (42014005735106899704353353650478506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((85157064784604902465891857978313884790609 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 42014005735106899704353353650478506250000) * (42014005735106899704353353650478506250000 : Int) = (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P01U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P01LogArgument = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := rfl
  have hInt23 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 = (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P01U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P01AtanArgument_exact : q11EdgeS004G033082P01U / q11EdgeS004G033082Y = q11EdgeS004G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P01U = N3.frac (291816834306393130103) (204973182965740422500) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (291816834306393130103 : Int) * 81989273186296169 * (199808206393750000000 : Int) = (291816834306393130103 : Int) * 204973182965740422500 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P01U / q11EdgeS004G033082Y) = N3.frac (291816834306393130103) (199808206393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P01AtanArgument = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hInt10 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291816834306393130103 : Int) * 199808206393750000000 = (291816834306393130103 : Int) * 199808206393750000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P01U / q11EdgeS004G033082Y) = q11EdgeS004G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P01LogK : Int := 2
def q11EdgeS004G033082P01LogDown : Rat := ((409171103623 : Rat) / 549755813888)
def q11EdgeS004G033082P01LogUp : Rat := ((818342207247 : Rat) / 1099511627776)
def q11EdgeS004G033082P01LogY : Rat := ((-140584710265 : Rat) / 958926917511)
theorem q11EdgeS004G033082P01LogK_exact : logRed q11EdgeS004G033082P01LogArgument = q11EdgeS004G033082P01LogK := by
  have hBridge1 : q11EdgeS004G033082P01LogArgument = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := rfl
  have hInt2 : (42014005735106899704353353650478506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20031959117969972063864074677599528796289 : Int) * 125080384126892300845930920478313884790609 + (-59637377999313294259293267020971155958093 : Int) * 42014005735106899704353353650478506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P01LogArgument.num = (125080384126892300845930920478313884790609 : Int) ∧ q11EdgeS004G033082P01LogArgument.den = (42014005735106899704353353650478506250000 : Nat) := N3.canonical hInt2 (20031959117969972063864074677599528796289) (-59637377999313294259293267020971155958093) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 125080384126892300845930920478313884790609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (125080384126892300845930920478313884790609 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 125080384126892300845930920478313884790609 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42014005735106899704353353650478506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42014005735106899704353353650478506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42014005735106899704353353650478506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125080384126892300845930920478313884790609 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P01LogArgument / pow2z (2 : Int)) = N3.frac (125080384126892300845930920478313884790609) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (125080384126892300845930920478313884790609 : Int) * 3 ≤ (4 : Int) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296982939381033492731860896972714445628173 rfl
  have hBridge42 : (q11EdgeS004G033082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt45 : (2 : Int) * 168056022940427598817413414601914025000000 ≤ (125080384126892300845930920478313884790609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39129106499821704902965932231113604371827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 125080384126892300845930920478313884790609 : Int) - (Nat.log2 42014005735106899704353353650478506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G033082P01LogDown_exact : rdn (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK) = q11EdgeS004G033082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogArgument = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := rfl
  have hInt10 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125080384126892300845930920478313884790609 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK) = N3.frac (125080384126892300845930920478313884790609) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818342207246 : Int) * 168056022940427598817413414601914025000000 ≤ (125080384126892300845930920478313884790609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152773856053535115340862339160605358355584 rfl
  have hInt18 : (125080384126892300845930920478313884790609 : Int) * 1099511627776 < ((818342207246 : Int)+1) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15282166886892483476551075441308666644415 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK)) = N3.frac (818342207246) 1099511627776 := root129_rdn_cert (818342207246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P01LogDown = N3.frac (409171103623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818342207246 : Int) * 549755813888 = (409171103623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK)) = q11EdgeS004G033082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P01LogUp_exact : rup (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK) = q11EdgeS004G033082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogArgument = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := rfl
  have hInt10 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125080384126892300845930920478313884790609 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (125080384126892300845930920478313884790609 : Int) * 42014005735106899704353353650478506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK) = N3.frac (125080384126892300845930920478313884790609) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818342207247 : Int)-1) * 168056022940427598817413414601914025000000 < (125080384126892300845930920478313884790609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152773856053535115340862339160605358355583 rfl
  have hInt18 : (125080384126892300845930920478313884790609 : Int) * 1099511627776 ≤ (818342207247 : Int) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15282166886892483476551075441308666644416 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK)) = N3.frac (818342207247) 1099511627776 := root129_rup_cert (818342207247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P01LogUp = N3.frac (818342207247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818342207247 : Int) * 1099511627776 = (818342207247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P01LogArgument / pow2z q11EdgeS004G033082P01LogK)) = q11EdgeS004G033082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P01LogY_exact : logCoordinate q11EdgeS004G033082P01LogDown = q11EdgeS004G033082P01LogY := by
  have hBridge1 : q11EdgeS004G033082P01LogDown = N3.frac (409171103623) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409171103623 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140584710265 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P01LogDown - (1 : Rat)) = N3.frac (-140584710265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409171103623 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958926917511 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P01LogDown + (1 : Rat)) = N3.frac (958926917511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140584710265 : Int) * 549755813888 * (958926917511 : Int) = (-140584710265 : Int) * 549755813888 * (958926917511 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P01LogDown - (1 : Rat)) / (q11EdgeS004G033082P01LogDown + (1 : Rat))) = N3.frac (-140584710265) (958926917511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P01LogDown = ((q11EdgeS004G033082P01LogDown - (1 : Rat)) / (q11EdgeS004G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P01LogDown = N3.frac (-140584710265) (958926917511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt23 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140584710265 : Int) * 958926917511 = (-140584710265 : Int) * 958926917511 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P01LogDown = q11EdgeS004G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P01LogH0 : Rat := ((50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052 : Rat) / 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277)
def q11EdgeS004G033082P01LogH1 : Rat := ((18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519 : Rat) / 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837)
def q11EdgeS004G033082P01LogH2 : Rat := ((60804019148881091470233878940689952032547324818754263585573871840628415072 : Rat) / 299346226133603064156570571361661263209016303534574614936491341461851475985)
def q11EdgeS004G033082P01LogH3 : Rat := ((9459330584921492567159446879792211473009821403351 : Rat) / 65107761471689075340980824118679983786119963917357)
def q11EdgeS004G033082P01LogH4 : Rat := ((1143647301249030683346484 : Rat) / 10114949164398630182786331)
def q11EdgeS004G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P01LogP1 : Rat := ((19764060760293996370225 : Rat) / 919540833127148198435121)
def q11EdgeS004G033082P01LogP2 : Rat := ((390618097736592901848779143607705475266550625 : Rat) / 845555343788169809623127585956882906313246284641)
def q11EdgeS004G033082P01LogP3 : Rat := ((7720199817736480890402739927385497377421133169185199398106205140625 : Rat) / 777522665282085880926157328212107177166276113076817181653224263537276561)
def q11EdgeS004G033082P01LogP4 : Rat := ((152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625 : Rat) / 714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881)
def q11EdgeS004G033082P01LogP5 : Rat := ((3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625 : Rat) / 657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601)
def q11EdgeS004G033082P01LogP6 : Rat := ((59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625 : Rat) / 604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721)
theorem q11EdgeS004G033082P01LogH6_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 6 0 = q11EdgeS004G033082P01LogH6 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P01LogH5_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 5 1 = q11EdgeS004G033082P01LogH5 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919540833127148198435121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH6)) = q11EdgeS004G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 5 0 q11EdgeS004G033082P01LogH6 q11EdgeS004G033082P01LogH5 q11EdgeS004G033082P01LogH6_exact hBridge32
theorem q11EdgeS004G033082P01LogH4_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 4 2 = q11EdgeS004G033082P01LogH4 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH4 = N3.frac (1143647301249030683346484) (10114949164398630182786331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (1 : Int) * (10114949164398630182786331 : Int) = (19764060760293996370225 : Int) * 919540833127148198435121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH5) = N3.frac (19764060760293996370225) (10114949164398630182786331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10114949164398630182786331 + (19764060760293996370225 : Int) * 9) * (10114949164398630182786331 : Int) = (1143647301249030683346484 : Int) * 9 * 10114949164398630182786331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH5)) = N3.frac (1143647301249030683346484) (10114949164398630182786331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1143647301249030683346484 : Int) * 10114949164398630182786331 = (1143647301249030683346484 : Int) * 10114949164398630182786331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH5)) = q11EdgeS004G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 4 1 q11EdgeS004G033082P01LogH5 q11EdgeS004G033082P01LogH4 q11EdgeS004G033082P01LogH5_exact hBridge32
theorem q11EdgeS004G033082P01LogH3_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 3 3 = q11EdgeS004G033082P01LogH3 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH3 = N3.frac (9459330584921492567159446879792211473009821403351) (65107761471689075340980824118679983786119963917357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH4 = N3.frac (1143647301249030683346484) (10114949164398630182786331) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10114949164398630182786331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9301108781669867905854403445525711969445709131051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (1143647301249030683346484 : Int) * (9301108781669867905854403445525711969445709131051 : Int) = (22603114750232094472149062038071357652016038900 : Int) * 919540833127148198435121 * 10114949164398630182786331 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH4) = N3.frac (22603114750232094472149062038071357652016038900) (9301108781669867905854403445525711969445709131051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9301108781669867905854403445525711969445709131051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65107761471689075340980824118679983786119963917357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9301108781669867905854403445525711969445709131051 + (22603114750232094472149062038071357652016038900 : Int) * 7) * (65107761471689075340980824118679983786119963917357 : Int) = (9459330584921492567159446879792211473009821403351 : Int) * 7 * 9301108781669867905854403445525711969445709131051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH4)) = N3.frac (9459330584921492567159446879792211473009821403351) (65107761471689075340980824118679983786119963917357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65107761471689075340980824118679983786119963917357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65107761471689075340980824118679983786119963917357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9459330584921492567159446879792211473009821403351 : Int) * 65107761471689075340980824118679983786119963917357 = (9459330584921492567159446879792211473009821403351 : Int) * 65107761471689075340980824118679983786119963917357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH4)) = q11EdgeS004G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 3 2 q11EdgeS004G033082P01LogH4 q11EdgeS004G033082P01LogH3 q11EdgeS004G033082P01LogH4_exact hBridge32
theorem q11EdgeS004G033082P01LogH2_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 2 4 = q11EdgeS004G033082P01LogH2 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH2 = N3.frac (60804019148881091470233878940689952032547324818754263585573871840628415072) (299346226133603064156570571361661263209016303534574614936491341461851475985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH3 = N3.frac (9459330584921492567159446879792211473009821403351) (65107761471689075340980824118679983786119963917357) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65107761471689075340980824118679983786119963917357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59869245226720612831314114272332252641803260706914922987298268292370295197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (9459330584921492567159446879792211473009821403351 : Int) * (59869245226720612831314114272332252641803260706914922987298268292370295197 : Int) = (186954784432095727783952933671539878148812822367868119655120709651623975 : Int) * 919540833127148198435121 * 65107761471689075340980824118679983786119963917357 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH3) = N3.frac (186954784432095727783952933671539878148812822367868119655120709651623975) (59869245226720612831314114272332252641803260706914922987298268292370295197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59869245226720612831314114272332252641803260706914922987298268292370295197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299346226133603064156570571361661263209016303534574614936491341461851475985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59869245226720612831314114272332252641803260706914922987298268292370295197 + (186954784432095727783952933671539878148812822367868119655120709651623975 : Int) * 5) * (299346226133603064156570571361661263209016303534574614936491341461851475985 : Int) = (60804019148881091470233878940689952032547324818754263585573871840628415072 : Int) * 5 * 59869245226720612831314114272332252641803260706914922987298268292370295197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH3)) = N3.frac (60804019148881091470233878940689952032547324818754263585573871840628415072) (299346226133603064156570571361661263209016303534574614936491341461851475985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299346226133603064156570571361661263209016303534574614936491341461851475985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299346226133603064156570571361661263209016303534574614936491341461851475985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60804019148881091470233878940689952032547324818754263585573871840628415072 : Int) * 299346226133603064156570571361661263209016303534574614936491341461851475985 = (60804019148881091470233878940689952032547324818754263585573871840628415072 : Int) * 299346226133603064156570571361661263209016303534574614936491341461851475985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH3)) = q11EdgeS004G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 2 3 q11EdgeS004G033082P01LogH3 q11EdgeS004G033082P01LogH2 q11EdgeS004G033082P01LogH3_exact hBridge32
theorem q11EdgeS004G033082P01LogH1_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 1 5 = q11EdgeS004G033082P01LogH1 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH1 = N3.frac (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519) (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH2 = N3.frac (60804019148881091470233878940689952032547324818754263585573871840628415072) (299346226133603064156570571361661263209016303534574614936491341461851475985) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299346226133603064156570571361661263209016303534574614936491341461851475985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (60804019148881091470233878940689952032547324818754263585573871840628415072 : Int) * (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) = (240346865785713107751536509911333123466627147849602705514317054405406928812050373686832536406240 : Int) * 919540833127148198435121 * 299346226133603064156570571361661263209016303534574614936491341461851475985 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH2) = N3.frac (240346865785713107751536509911333123466627147849602705514317054405406928812050373686832536406240) (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 + (240346865785713107751536509911333123466627147849602705514317054405406928812050373686832536406240 : Int) * 3) * (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) = (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519 : Int) * 3 * 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH2)) = N3.frac (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519) (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519 : Int) * 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 = (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519 : Int) * 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH2)) = q11EdgeS004G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 1 4 q11EdgeS004G033082P01LogH2 q11EdgeS004G033082P01LogH1 q11EdgeS004G033082P01LogH2_exact hBridge32
theorem q11EdgeS004G033082P01LogH0_exact : hsum (q11EdgeS004G033082P01LogY ^ 2) 0 6 = q11EdgeS004G033082P01LogH0 := by
  have hBridge1 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt2 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge6 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge8 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P01LogH0 = N3.frac (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052) (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P01LogH1 = N3.frac (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519) (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837) := rfl
  have hInt19 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19764060760293996370225 : Int) * (18591085410609784058893223958541585064959152771026343810525521469145723161131020067577185943877519 : Int) * (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) = (367435341655107032419707326886089283685220474178503088384449329475027936312386902877330041690132562391574321147978471775 : Int) * 919540833127148198435121 * 55052215634472212853425062345890755824477576869530223315033613244220948696956909081671060222413837 := rfl
  have hBridge23 : ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH1) = N3.frac (367435341655107032419707326886089283685220474178503088384449329475027936312386902877330041690132562391574321147978471775) (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 + (367435341655107032419707326886089283685220474178503088384449329475027936312386902877330041690132562391574321147978471775 : Int) * 1) * (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) = (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052 : Int) * 1 * 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH1)) = N3.frac (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052) (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052 : Int) * 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 = (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052 : Int) * 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P01LogY ^ 2) * q11EdgeS004G033082P01LogH1)) = q11EdgeS004G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 0 5 q11EdgeS004G033082P01LogH1 q11EdgeS004G033082P01LogH0 q11EdgeS004G033082P01LogH1_exact hBridge32
theorem q11EdgeS004G033082P01LogP0_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P01LogP0 := by
  have hBridge1 : q11EdgeS004G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P01LogP1_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P01LogP1 := by
  have hBridge1 : q11EdgeS004G033082P01LogP1 = N3.frac (19764060760293996370225) (919540833127148198435121) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19764060760293996370225 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 1 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP0 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19764060760293996370225 : Int) * 919540833127148198435121 = (19764060760293996370225 : Int) * 919540833127148198435121 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP0 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 0 q11EdgeS004G033082P01LogP0 q11EdgeS004G033082P01LogP1 q11EdgeS004G033082P01LogP0_exact hBridge19
theorem q11EdgeS004G033082P01LogP2_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P01LogP2 := by
  have hBridge1 : q11EdgeS004G033082P01LogP2 = N3.frac (390618097736592901848779143607705475266550625) (845555343788169809623127585956882906313246284641) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP1 = N3.frac (19764060760293996370225) (919540833127148198435121) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845555343788169809623127585956882906313246284641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19764060760293996370225 : Int) * (19764060760293996370225 : Int) * (845555343788169809623127585956882906313246284641 : Int) = (390618097736592901848779143607705475266550625 : Int) * 919540833127148198435121 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP1 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (390618097736592901848779143607705475266550625) (845555343788169809623127585956882906313246284641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845555343788169809623127585956882906313246284641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845555343788169809623127585956882906313246284641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390618097736592901848779143607705475266550625 : Int) * 845555343788169809623127585956882906313246284641 = (390618097736592901848779143607705475266550625 : Int) * 845555343788169809623127585956882906313246284641 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP1 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 1 q11EdgeS004G033082P01LogP1 q11EdgeS004G033082P01LogP2 q11EdgeS004G033082P01LogP1_exact hBridge19
theorem q11EdgeS004G033082P01LogP3_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P01LogP3 := by
  have hBridge1 : q11EdgeS004G033082P01LogP3 = N3.frac (7720199817736480890402739927385497377421133169185199398106205140625) (777522665282085880926157328212107177166276113076817181653224263537276561) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP2 = N3.frac (390618097736592901848779143607705475266550625) (845555343788169809623127585956882906313246284641) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (845555343788169809623127585956882906313246284641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777522665282085880926157328212107177166276113076817181653224263537276561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390618097736592901848779143607705475266550625 : Int) * (19764060760293996370225 : Int) * (777522665282085880926157328212107177166276113076817181653224263537276561 : Int) = (7720199817736480890402739927385497377421133169185199398106205140625 : Int) * 845555343788169809623127585956882906313246284641 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP2 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (7720199817736480890402739927385497377421133169185199398106205140625) (777522665282085880926157328212107177166276113076817181653224263537276561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777522665282085880926157328212107177166276113076817181653224263537276561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777522665282085880926157328212107177166276113076817181653224263537276561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7720199817736480890402739927385497377421133169185199398106205140625 : Int) * 777522665282085880926157328212107177166276113076817181653224263537276561 = (7720199817736480890402739927385497377421133169185199398106205140625 : Int) * 777522665282085880926157328212107177166276113076817181653224263537276561 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP2 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 2 q11EdgeS004G033082P01LogP2 q11EdgeS004G033082P01LogP3 q11EdgeS004G033082P01LogP2_exact hBridge19
theorem q11EdgeS004G033082P01LogP4_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P01LogP4 := by
  have hBridge1 : q11EdgeS004G033082P01LogP4 = N3.frac (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625) (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP3 = N3.frac (7720199817736480890402739927385497377421133169185199398106205140625) (777522665282085880926157328212107177166276113076817181653224263537276561) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (777522665282085880926157328212107177166276113076817181653224263537276561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7720199817736480890402739927385497377421133169185199398106205140625 : Int) * (19764060760293996370225 : Int) * (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 : Int) = (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625 : Int) * 777522665282085880926157328212107177166276113076817181653224263537276561 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP3 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625) (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625 : Int) * 714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 = (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625 : Int) * 714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP3 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 3 q11EdgeS004G033082P01LogP3 q11EdgeS004G033082P01LogP4 q11EdgeS004G033082P01LogP3_exact hBridge19
theorem q11EdgeS004G033082P01LogP5_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P01LogP5 := by
  have hBridge1 : q11EdgeS004G033082P01LogP5 = N3.frac (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625) (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP4 = N3.frac (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625) (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152582498279354444710324884752668439687217944367095710619833266776172923425392985687890625 : Int) * (19764060760293996370225 : Int) * (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 : Int) = (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625 : Int) * 714963839408730037057468342154425400317890608695197705390046925249622710350089728333390392498881 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP4 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625) (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625 : Int) * 657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 = (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625 : Int) * 657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP4 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 4 q11EdgeS004G033082P01LogP4 q11EdgeS004G033082P01LogP5 q11EdgeS004G033082P01LogP4_exact hBridge19
theorem q11EdgeS004G033082P01LogP6_exact : (q11EdgeS004G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P01LogP6 := by
  have hBridge1 : q11EdgeS004G033082P01LogP6 = N3.frac (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625) (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721) := rfl
  have hBridge2 : q11EdgeS004G033082P01LogP5 = N3.frac (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625) (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601) := rfl
  have hBridge3 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hInt4 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge8 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge10 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge9.trans hBridge8
  have hInt11 : (657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3015649766950615399484914136392792581810346815984535779398174069480968944173193223017273120120790218486806640625 : Int) * (19764060760293996370225 : Int) * (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 : Int) = (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625 : Int) * 657438444545688209875022498663505691846136905004883293782490738593269274458992066378860444678759510626771597140943599601 * 919540833127148198435121 := rfl
  have hBridge15 : (q11EdgeS004G033082P01LogP5 * (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625) (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625 : Int) * 604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 = (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625 : Int) * 604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 := rfl
  have hBridge19 : (q11EdgeS004G033082P01LogP5 * (q11EdgeS004G033082P01LogY ^ 2)) = q11EdgeS004G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01LogY ^ 2) 5 q11EdgeS004G033082P01LogP5 q11EdgeS004G033082P01LogP6 q11EdgeS004G033082P01LogP5_exact hBridge19
def q11EdgeS004G033082P01LogPositive : QI := ⟨((1199516136709 : Rat) / 1099511627776), ((149939517097 : Rat) / 137438953472)⟩
theorem q11EdgeS004G033082P01LogPositive_exact : logPos q11EdgeS004G033082P01LogArgument q11EdgeS004G033082P01LogK = q11EdgeS004G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P01LogArgument q11EdgeS004G033082P01LogK q11EdgeS004G033082P01LogDown q11EdgeS004G033082P01LogUp q11EdgeS004G033082P01LogY q11EdgeS004G033082P01LogH0 q11EdgeS004G033082P01LogP6 q11EdgeS004G033082P01LogPositive
    q11EdgeS004G033082P01LogDown_exact q11EdgeS004G033082P01LogUp_exact q11EdgeS004G033082P01LogY_exact q11EdgeS004G033082P01LogH0_exact q11EdgeS004G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01LogDown = N3.frac (409171103623) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P01LogUp = N3.frac (818342207247) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P01LogY = N3.frac (-140584710265) (958926917511) := rfl
  have hBridge7 : q11EdgeS004G033082P01LogH0 = N3.frac (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052) (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277) := rfl
  have hBridge8 : q11EdgeS004G033082P01LogP6 = N3.frac (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625) (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409171103623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409171103622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958926917511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958926917510 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140584710265 : Int) * 1 < (0 : Int) * 958926917511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140584710264 rfl
  have hBridge16 : q11EdgeS004G033082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082P01LogY) = N3.frac (140584710265) (958926917511) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140584710265) (958926917511))
  have hInt18 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140584710265 : Int) * (50990195571673099192796439723976027555837762159554516709636236201156762069654776014049584281954614880652987301000635641052 : Int) * (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) = (-7168441870799348691313892853718706407743107902546952433096311399884727653407958434508632375622287600876257773717898706178127959798780 : Int) * 958926917511 * 50622760230017992160376732397089938272152541685376013621251786871681734133342389111172254240264482318261412979852657169277 := rfl
  have hBridge22 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0) = N3.frac (-7168441870799348691313892853718706407743107902546952433096311399884727653407958434508632375622287600876257773717898706178127959798780) (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7168441870799348691313892853718706407743107902546952433096311399884727653407958434508632375622287600876257773717898706178127959798780 : Int) * (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) = (-14336883741598697382627785707437412815486215805093904866192622799769455306815916869017264751244575201752515547435797412356255919597560 : Int) * 1 * 48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) = N3.frac (-14336883741598697382627785707437412815486215805093904866192622799769455306815916869017264751244575201752515547435797412356255919597560) (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579711112334076475554515856809065999537097111403526141375041664160223311444903689151702872925013633508159670581367367201124150065222246868388290988462371431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140584710265 : Int) * (59601485225778392760164863789328632903722236861694452687667308071153036387732160642236485946896723637179894441477790219395176025390625 : Int) * (579711112334076475554515856809065999537097111403526141375041664160223311444903689151702872925013633508159670581367367201124150065222246868388290988462371431 : Int) = (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 958926917511 * 604541495027358556872729472299400726063989859182175113906986282828218201867081584902078812998896515557633002736346072140606422461465188999986721 := rfl
  have hBridge32 : ((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) = N3.frac (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625) (579711112334076475554515856809065999537097111403526141375041664160223311444903689151702872925013633508159670581367367201124150065222246868388290988462371431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958926917511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140584710265 : Int) * (-140584710265 : Int) * (919540833127148198435121 : Int) = (19764060760293996370225 : Int) * 958926917511 * 958926917511 := rfl
  have hBridge37 : (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) = N3.frac (19764060760293996370225) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082P01LogY ^ 2) = (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogY) := pow_two q11EdgeS004G033082P01LogY
  have hBridge39 : (q11EdgeS004G033082P01LogY ^ 2) = N3.frac (19764060760293996370225) (919540833127148198435121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919540833127148198435121 - (19764060760293996370225 : Int) * 1) * (919540833127148198435121 : Int) = (899776772366854202064896 : Int) * 1 * 919540833127148198435121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2)) = N3.frac (899776772366854202064896) (919540833127148198435121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (579711112334076475554515856809065999537097111403526141375041664160223311444903689151702872925013633508159670581367367201124150065222246868388290988462371431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919540833127148198435121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (567251148366381694703938329256240873267158882942193398656591792214784382332498750256869390177929467347714007377214135075876444437764275050475924190664851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899776772366854202064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 919540833127148198435121 * (567251148366381694703938329256240873267158882942193398656591792214784382332498750256869390177929467347714007377214135075876444437764275050475924190664851456 : Int) = (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 579711112334076475554515856809065999537097111403526141375041664160223311444903689151702872925013633508159670581367367201124150065222246868388290988462371431 * (899776772366854202064896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))) = N3.frac (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625) (567251148366381694703938329256240873267158882942193398656591792214784382332498750256869390177929467347714007377214135075876444437764275050475924190664851456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (567251148366381694703938329256240873267158882942193398656591792214784382332498750256869390177929467347714007377214135075876444437764275050475924190664851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * (283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 : Int) = (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 1 * 567251148366381694703938329256240873267158882942193398656591792214784382332498750256869390177929467347714007377214135075876444437764275050475924190664851456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2)))) = N3.frac (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625) (283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G033082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G033082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818342207247 : Int) * 549755813888 - (409171103623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818342207246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409171103623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818342207246 : Int) = (1 : Int) * 1099511627776 * (409171103623 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) / q11EdgeS004G033082P01LogDown) = N3.frac (1) (818342207246) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14336883741598697382627785707437412815486215805093904866192622799769455306815916869017264751244575201752515547435797412356255919597560 : Int) * 283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 - (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547) * (21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056 : Int) = (-6449997490052439477684413796648939502338903197005352976126002117434390499308937532325992359140476349389343314225760216951834173630509758510417887581226080005 : Int) * 48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 * 283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) = N3.frac (-6449997490052439477684413796648939502338903197005352976126002117434390499308937532325992359140476349389343314225760216951834173630509758510417887581226080005) (21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6449997490052439477684413796648939502338903197005352976126002117434390499308937532325992359140476349389343314225760216951834173630509758510417887581226080005 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056) * (10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000 : Int) = (11360893077961354393782887038564675389657548185777907226234873498356050327055540055668420688298715259452574205891405334628201659524808480545967726892622444982053895770870327 : Int) * 21839169212105695246101625676365273620785616993274445848278784000269198719801201884889471521850284492886989284022744200421243110853924589443323081340596781056 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogK : Rat) * L2.lo)) = N3.frac (11360893077961354393782887038564675389657548185777907226234873498356050327055540055668420688298715259452574205891405334628201659524808480545967726892622444982053895770870327) (10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14336883741598697382627785707437412815486215805093904866192622799769455306815916869017264751244575201752515547435797412356255919597560 : Int) * 283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 + (8379057531829733455285151009455955855638336309239017508053459043895545625044328004311252698456220068410712441738439136426121605068215299072265625 : Int) * 48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547) * (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) = (-2149999162920688205927544948178342082294228665079016394834397807064719268849674502023055282158847811275695141230170166974704848873629010443304243841365724585 : Int) * 48543527423269594554419423550027984533948502209141553528804124626062503009129050237928740850366019210826580013465473686297448542509547 * 283625574183190847351969164628120436633579441471096699328295896107392191166249375128434695088964733673857003688607067537938222218882137525237962095332425728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) = N3.frac (-2149999162920688205927544948178342082294228665079016394834397807064719268849674502023055282158847811275695141230170166974704848873629010443304243841365724585) (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818342207246 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2149999162920688205927544948178342082294228665079016394834397807064719268849674502023055282158847811275695141230170166974704848873629010443304243841365724585 : Int) * 818342207246 + (1 : Int) * 7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352) * (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) = (-2149999162911792510451686940370239207993874855438137349768309413480043125521297043690207885456322159617848473192187963655862760378363043304389198715700661673 : Int) * 7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 * 818342207246 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) / q11EdgeS004G033082P01LogDown)) = N3.frac (-2149999162911792510451686940370239207993874855438137349768309413480043125521297043690207885456322159617848473192187963655862760378363043304389198715700661673) (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2149999162911792510451686940370239207993874855438137349768309413480043125521297043690207885456322159617848473192187963655862760378363043304389198715700661673 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352) * (3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000 : Int) = (3786964359529792823156293302005516591329668104639717923700898891735903051682596827837792536976836455360581356481944620656366703945674462571466777808530948941531330392575811 : Int) * 7279723070701898415367208558788424540261872331091481949426261333423066239933733961629823840616761497628996428007581400140414370284641529814441027113532260352 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) / q11EdgeS004G033082P01LogDown)) + ((q11EdgeS004G033082P01LogK : Rat) * L2.hi)) = N3.frac (3786964359529792823156293302005516591329668104639717923700898891735903051682596827837792536976836455360581356481944620656366703945674462571466777808530948941531330392575811) (3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1199516136709 : Int) * 10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000 ≤ (11360893077961354393782887038564675389657548185777907226234873498356050327055540055668420688298715259452574205891405334628201659524808480545967726892622444982053895770870327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1085369383993168484204940846537925045098439699833057611451040837289917051459188850458797822513315163758030362184406710281424831282198429753925440637130046791875563987402752 rfl
  have hInt115 : (11360893077961354393782887038564675389657548185777907226234873498356050327055540055668420688298715259452574205891405334628201659524808480545967726892622444982053895770870327 : Int) * 1099511627776 < ((1199516136709 : Int)+1) * 10413727384617660162974179113562237558739479538571570324077026367315863952541924421734557877469198461955542222987529850206967883517229361268674412412928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9328358000624491678769238267024312513641039838738512712625985530025946901082735571275760054955883298197511860803123139925543052235030931514748971775797953208124436012597247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogK : Rat) * L2.lo))) = N3.frac (1199516136709) 1099511627776 := root129_rdn_cert (1199516136709 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1199516136776 : Int)-1) * 3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000 < (3786964359529792823156293302005516591329668104639717923700898891735903051682596827837792536976836455360581356481944620656366703945674462571466777808530948941531330392575811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1433045246417146420881777669995801047068406649155165389424740482000852672311066257153869993556161918341923638349738252248022689280375599214077521234657330043891058093326335 rfl
  have hInt119 : (3786964359529792823156293302005516591329668104639717923700898891735903051682596827837792536976836455360581356481944620656366703945674462571466777808530948941531330392575811 : Int) * 1099511627776 ≤ (1199516136776 : Int) * 3471242461539220054324726371187412519579826512857190108025675455771954650847308140578185959156399487318514074329176616735655961172409787089558137470976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2038197215122073633442948701191611472511419863702024718600934973771101978536241883424315965600237568976590435979438364487633271892034187875480616236318669956108941906673664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) / q11EdgeS004G033082P01LogDown)) + ((q11EdgeS004G033082P01LogK : Rat) * L2.hi))) = N3.frac (1199516136776) 1099511627776 := root129_rup_cert (1199516136776 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082P01LogPositive.lo = N3.frac (1199516136709) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G033082P01LogPositive.hi = N3.frac (149939517097) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1199516136709 : Int) * 1099511627776 = (1199516136709 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogK : Rat) * L2.lo))) = q11EdgeS004G033082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1199516136776 : Int) * 137438953472 = (149939517097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082P01LogY * q11EdgeS004G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P01LogY) * q11EdgeS004G033082P01LogP6) / ((1 : Rat) - (q11EdgeS004G033082P01LogY ^ 2))))) + ((q11EdgeS004G033082P01LogUp - q11EdgeS004G033082P01LogDown) / q11EdgeS004G033082P01LogDown)) + ((q11EdgeS004G033082P01LogK : Rat) * L2.hi))) = q11EdgeS004G033082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082P01LogValue : QI := ⟨((1199516136709 : Rat) / 1099511627776), ((149939517097 : Rat) / 137438953472)⟩
theorem q11EdgeS004G033082P01LogValue_exact : logI q11EdgeS004G033082P01LogArgument = q11EdgeS004G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P01LogArgument q11EdgeS004G033082P01LogK q11EdgeS004G033082P01LogPositive q11EdgeS004G033082P01LogValue q11EdgeS004G033082P01LogK_exact q11EdgeS004G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01LogArgument = N3.frac (125080384126892300845930920478313884790609) (42014005735106899704353353650478506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42014005735106899704353353650478506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42014005735106899704353353650478506249999 rfl
  have hInt7 : (0 : Int) * 42014005735106899704353353650478506250000 < (125080384126892300845930920478313884790609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125080384126892300845930920478313884790608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P01LogPositive.lo = N3.frac (1199516136709) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082P01LogPositive.hi = N3.frac (149939517097) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G033082P01LogValue.lo = N3.frac (1199516136709) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082P01LogValue.hi = N3.frac (149939517097) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1199516136709 : Int) * 1099511627776 = (1199516136709 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082P01LogPositive.lo = q11EdgeS004G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (149939517097 : Int) * 137438953472 = (149939517097 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G033082P01LogPositive.hi = q11EdgeS004G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P01AtanMagnitude : Rat := ((291816834306393130103 : Rat) / 199808206393750000000)
def q11EdgeS004G033082P01AtanReduced : Rat := ((199808206393750000000 : Rat) / 291816834306393130103)
def q11EdgeS004G033082P01AtanRatio : Rat := ((-76217677344179390309 : Rat) / 1766691956406822520412)
def q11EdgeS004G033082P01AtanDown : Rat := ((-23717270625 : Rat) / 549755813888)
def q11EdgeS004G033082P01AtanUp : Rat := ((-47434541249 : Rat) / 1099511627776)
def q11EdgeS004G033082P01AtanIndex : Nat := 3
theorem q11EdgeS004G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P01AtanArgument = q11EdgeS004G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P01AtanArgument = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt5 : (0 : Int) * 199808206393750000000 ≤ (291816834306393130103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291816834306393130103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P01AtanMagnitude = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hInt8 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (291816834306393130103 : Int) * 199808206393750000000 = (291816834306393130103 : Int) * 199808206393750000000 := rfl
  have hBridge11 : q11EdgeS004G033082P01AtanArgument = q11EdgeS004G033082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P01AtanMagnitude = q11EdgeS004G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P01AtanMagnitude = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt5 : (1 : Int) * 199808206393750000000 < (291816834306393130103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92008627912643130102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 199808206393750000000 * (291816834306393130103 : Int) = (199808206393750000000 : Int) * 1 * (291816834306393130103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082P01AtanMagnitude) = N3.frac (199808206393750000000) (291816834306393130103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082P01AtanReduced = N3.frac (199808206393750000000) (291816834306393130103) := rfl
  have hInt14 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (199808206393750000000 : Int) * 291816834306393130103 = (199808206393750000000 : Int) * 291816834306393130103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082P01AtanMagnitude) = q11EdgeS004G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082P01AtanIndex_exact : atIdx q11EdgeS004G033082P01AtanReduced = q11EdgeS004G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P01AtanReduced = N3.frac (199808206393750000000) (291816834306393130103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (291816834306393130103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291816834306393130102 rfl
  have hInt12 : (1 : Int) * 291816834306393130103 ≤ (199808206393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1306648816843606869897 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (291816834306393130103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291816834306393130102 rfl
  have hInt24 : (3 : Int) * 291816834306393130103 ≤ (199808206393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723015148230820609691 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (291816834306393130103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291816834306393130102 rfl
  have hInt36 : (5 : Int) * 291816834306393130103 ≤ (199808206393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139381479618034349485 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P01AtanIndex]
theorem q11EdgeS004G033082P01AtanRatio_exact : (q11EdgeS004G033082P01AtanReduced - (q11EdgeS004G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P01AtanReduced * ((q11EdgeS004G033082P01AtanIndex : Rat) / 4)) = q11EdgeS004G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P01AtanReduced = N3.frac (199808206393750000000) (291816834306393130103) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1167267337225572520412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((199808206393750000000 : Int) * 4 - (3 : Int) * 291816834306393130103) * (1167267337225572520412 : Int) = (-76217677344179390309 : Int) * 291816834306393130103 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P01AtanReduced - ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-76217677344179390309) (1167267337225572520412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199808206393750000000 : Int) * (3 : Int) * (291816834306393130103 : Int) = (149856154795312500000 : Int) * 291816834306393130103 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P01AtanReduced * ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (149856154795312500000) (291816834306393130103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 291816834306393130103 + (149856154795312500000 : Int) * 1) * (291816834306393130103 : Int) = (441672989101705630103 : Int) * 1 * 291816834306393130103 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P01AtanReduced * ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (441672989101705630103) (291816834306393130103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1167267337225572520412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (291816834306393130103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1766691956406822520412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (441672989101705630103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-76217677344179390309 : Int) * 291816834306393130103 * (1766691956406822520412 : Int) = (-76217677344179390309 : Int) * 1167267337225572520412 * (441672989101705630103 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P01AtanReduced - ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P01AtanReduced * ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-76217677344179390309) (1766691956406822520412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P01AtanRatio = N3.frac (-76217677344179390309) (1766691956406822520412) := rfl
  have hInt35 : (1766691956406822520412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1766691956406822520412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-76217677344179390309 : Int) * 1766691956406822520412 = (-76217677344179390309 : Int) * 1766691956406822520412 := rfl
  have hBridge38 : ((q11EdgeS004G033082P01AtanReduced - ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P01AtanReduced * ((q11EdgeS004G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P01AtanDown_exact : rdn q11EdgeS004G033082P01AtanRatio = q11EdgeS004G033082P01AtanDown := by
  have hBridge1 : q11EdgeS004G033082P01AtanRatio = N3.frac (-76217677344179390309) (1766691956406822520412) := rfl
  have hInt2 : 0 < (1766691956406822520412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-47434541250 : Int) * 1766691956406822520412 ≤ (-76217677344179390309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217986588312151372216 rfl
  have hInt4 : (-76217677344179390309 : Int) * 1099511627776 < ((-47434541250 : Int)+1) * 1766691956406822520412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1548705368094671148195 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P01AtanRatio) = N3.frac (-47434541250) 1099511627776 := root129_rdn_cert (-47434541250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47434541250 : Int) * 549755813888 = (-23717270625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P01AtanRatio) = q11EdgeS004G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P01AtanUp_exact : rup q11EdgeS004G033082P01AtanRatio = q11EdgeS004G033082P01AtanUp := by
  have hBridge1 : q11EdgeS004G033082P01AtanRatio = N3.frac (-76217677344179390309) (1766691956406822520412) := rfl
  have hInt2 : 0 < (1766691956406822520412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-47434541249 : Int)-1) * 1766691956406822520412 < (-76217677344179390309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217986588312151372215 rfl
  have hInt4 : (-76217677344179390309 : Int) * 1099511627776 ≤ (-47434541249 : Int) * 1766691956406822520412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548705368094671148196 rfl
  have hBridge5 : (rup q11EdgeS004G033082P01AtanRatio) = N3.frac (-47434541249) 1099511627776 := root129_rup_cert (-47434541249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P01AtanUp = N3.frac (-47434541249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47434541249 : Int) * 1099511627776 = (-47434541249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P01AtanRatio) = q11EdgeS004G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P01AtanH0 : Rat := ((194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G033082P01AtanH1 : Rat := ((641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G033082P01AtanH2 : Rat := ((2122915964187251821433340641824685570182671061667896308203466489604011293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G033082P01AtanH3 : Rat := ((1003330078622097886344517141709979301436393857671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G033082P01AtanH4 : Rat := ((3319483423607134839426359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P01AtanP1 : Rat := ((562508925899487890625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082P01AtanP2 : Rat := ((316416291716595558621051121631011962890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082P01AtanP3 : Rat := ((177986988390601195135247148128997593023914621412754058837890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082P01AtanP4 : Rat := ((100119269663681699125401335491165666238068673327453444920942210592329502105712890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082P01AtanP5 : Rat := ((56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082P01AtanP6 : Rat := ((31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082P01AtanH6_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 6 0 = q11EdgeS004G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P01AtanH5_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 5 1 = q11EdgeS004G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-562508925899487890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH6)) = q11EdgeS004G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 5 0 q11EdgeS004G033082P01AtanH6 q11EdgeS004G033082P01AtanH5 q11EdgeS004G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19f520d832304d49 : q11EdgeS004G033082P01AtanH4 = N3.frac (3319483423607134839426359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanH4_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 4 2 = q11EdgeS004G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH4 = N3.frac (3319483423607134839426359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19f520d832304d49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-562508925899487890625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-562508925899487890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH5) = N3.frac (-562508925899487890625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-562508925899487890625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319483423607134839426359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH5)) = N3.frac (3319483423607134839426359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319483423607134839426359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319483423607134839426359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH5)) = q11EdgeS004G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 4 1 q11EdgeS004G033082P01AtanH5 q11EdgeS004G033082P01AtanH4 q11EdgeS004G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d6c0ca103ccbbe0 : q11EdgeS004G033082P01AtanH3 = N3.frac (1003330078622097886344517141709979301436393857671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanH3_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 3 3 = q11EdgeS004G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH3 = N3.frac (1003330078622097886344517141709979301436393857671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d6c0ca103ccbbe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH4 = N3.frac (3319483423607134839426359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19f520d832304d49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-562508925899487890625 : Int) * (3319483423607134839426359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-207471006128267131502311540352182082437109375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH4) = N3.frac (-207471006128267131502311540352182082437109375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-207471006128267131502311540352182082437109375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003330078622097886344517141709979301436393857671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH4)) = N3.frac (1003330078622097886344517141709979301436393857671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003330078622097886344517141709979301436393857671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003330078622097886344517141709979301436393857671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH4)) = q11EdgeS004G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 3 2 q11EdgeS004G033082P01AtanH4 q11EdgeS004G033082P01AtanH3 q11EdgeS004G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1301d17859d93fd4 : q11EdgeS004G033082P01AtanH2 = N3.frac (2122915964187251821433340641824685570182671061667896308203466489604011293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanH2_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 2 4 = q11EdgeS004G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH2 = N3.frac (2122915964187251821433340641824685570182671061667896308203466489604011293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1301d17859d93fd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH3 = N3.frac (1003330078622097886344517141709979301436393857671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d6c0ca103ccbbe0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-562508925899487890625 : Int) * (1003330078622097886344517141709979301436393857671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-564382124848365019312832751327653834454100352116550157318194265234375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH3) = N3.frac (-564382124848365019312832751327653834454100352116550157318194265234375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-564382124848365019312832751327653834454100352116550157318194265234375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122915964187251821433340641824685570182671061667896308203466489604011293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH3)) = N3.frac (2122915964187251821433340641824685570182671061667896308203466489604011293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122915964187251821433340641824685570182671061667896308203466489604011293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122915964187251821433340641824685570182671061667896308203466489604011293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH3)) = q11EdgeS004G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 2 3 q11EdgeS004G033082P01AtanH3 q11EdgeS004G033082P01AtanH2 q11EdgeS004G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_699179cefcfb2799 : q11EdgeS004G033082P01AtanH1 = N3.frac (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanH1_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 1 5 = q11EdgeS004G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH1 = N3.frac (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_699179cefcfb2799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH2 = N3.frac (2122915964187251821433340641824685570182671061667896308203466489604011293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1301d17859d93fd4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-562508925899487890625 : Int) * (2122915964187251821433340641824685570182671061667896308203466489604011293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-238831835757969344675937917393675731301687285420980649705377192177567404832015126895849765625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH2) = N3.frac (-238831835757969344675937917393675731301687285420980649705377192177567404832015126895849765625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-238831835757969344675937917393675731301687285420980649705377192177567404832015126895849765625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH2)) = N3.frac (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH2)) = q11EdgeS004G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 1 4 q11EdgeS004G033082P01AtanH2 q11EdgeS004G033082P01AtanH1 q11EdgeS004G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fab84cf01069fab : q11EdgeS004G033082P01AtanH0 = N3.frac (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanH0_exact : hsum (-q11EdgeS004G033082P01AtanDown ^ 2) 0 6 = q11EdgeS004G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge8 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (-562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P01AtanH0 = N3.frac (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fab84cf01069fab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P01AtanH1 = N3.frac (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_699179cefcfb2799
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-562508925899487890625 : Int) * (641748355140812327686349808806629569776439657758824024011517477026244324680462245055906515914517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-120329725982673813450423007868454602765834947482414990530324806653146365993005397114063717040953178920455629715234375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH1) = N3.frac (-120329725982673813450423007868454602765834947482414990530324806653146365993005397114063717040953178920455629715234375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-120329725982673813450423007868454602765834947482414990530324806653146365993005397114063717040953178920455629715234375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH1)) = N3.frac (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P01AtanDown ^ 2)) * q11EdgeS004G033082P01AtanH1)) = q11EdgeS004G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P01AtanDown ^ 2) 0 5 q11EdgeS004G033082P01AtanH1 q11EdgeS004G033082P01AtanH0 q11EdgeS004G033082P01AtanH1_exact hBridge33
theorem q11EdgeS004G033082P01AtanP0_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62f50b2a1275fdd2 : q11EdgeS004G033082P01AtanP1 = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP1_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP1 = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_62f50b2a1275fdd2
  have hBridge2 : q11EdgeS004G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP0 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562508925899487890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (562508925899487890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP0 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 0 q11EdgeS004G033082P01AtanP0 q11EdgeS004G033082P01AtanP1 q11EdgeS004G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_98a5a388dc2bc957 : q11EdgeS004G033082P01AtanP2 = N3.frac (316416291716595558621051121631011962890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP2_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP2 = N3.frac (316416291716595558621051121631011962890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_98a5a388dc2bc957
  have hBridge2 : q11EdgeS004G033082P01AtanP1 = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_62f50b2a1275fdd2
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (562508925899487890625 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (316416291716595558621051121631011962890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP1 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (316416291716595558621051121631011962890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316416291716595558621051121631011962890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (316416291716595558621051121631011962890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP1 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 1 q11EdgeS004G033082P01AtanP1 q11EdgeS004G033082P01AtanP2 q11EdgeS004G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_467a3862b18dd779 : q11EdgeS004G033082P01AtanP3 = N3.frac (177986988390601195135247148128997593023914621412754058837890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP3_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP3 = N3.frac (177986988390601195135247148128997593023914621412754058837890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_467a3862b18dd779
  have hBridge2 : q11EdgeS004G033082P01AtanP2 = N3.frac (316416291716595558621051121631011962890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_98a5a388dc2bc957
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316416291716595558621051121631011962890625 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (177986988390601195135247148128997593023914621412754058837890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP2 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (177986988390601195135247148128997593023914621412754058837890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177986988390601195135247148128997593023914621412754058837890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (177986988390601195135247148128997593023914621412754058837890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP2 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 2 q11EdgeS004G033082P01AtanP2 q11EdgeS004G033082P01AtanP3 q11EdgeS004G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03b68ebc5d9a548f : q11EdgeS004G033082P01AtanP4 = N3.frac (100119269663681699125401335491165666238068673327453444920942210592329502105712890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP4_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP4 = N3.frac (100119269663681699125401335491165666238068673327453444920942210592329502105712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03b68ebc5d9a548f
  have hBridge2 : q11EdgeS004G033082P01AtanP3 = N3.frac (177986988390601195135247148128997593023914621412754058837890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_467a3862b18dd779
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177986988390601195135247148128997593023914621412754058837890625 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (100119269663681699125401335491165666238068673327453444920942210592329502105712890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP3 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (100119269663681699125401335491165666238068673327453444920942210592329502105712890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100119269663681699125401335491165666238068673327453444920942210592329502105712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (100119269663681699125401335491165666238068673327453444920942210592329502105712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP3 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 3 q11EdgeS004G033082P01AtanP3 q11EdgeS004G033082P01AtanP4 q11EdgeS004G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08528580e17e31a1 : q11EdgeS004G033082P01AtanP5 = N3.frac (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP5_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP5 = N3.frac (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08528580e17e31a1
  have hBridge2 : q11EdgeS004G033082P01AtanP4 = N3.frac (100119269663681699125401335491165666238068673327453444920942210592329502105712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_03b68ebc5d9a548f
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100119269663681699125401335491165666238068673327453444920942210592329502105712890625 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP4 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP4 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 4 q11EdgeS004G033082P01AtanP4 q11EdgeS004G033082P01AtanP5 q11EdgeS004G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d257db0b2395c3b6 : q11EdgeS004G033082P01AtanP6 = N3.frac (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanP6_exact : (q11EdgeS004G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P01AtanP6 = N3.frac (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d257db0b2395c3b6
  have hBridge2 : q11EdgeS004G033082P01AtanP5 = N3.frac (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08528580e17e31a1
  have hBridge3 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23717270625 : Int) * (-23717270625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (562508925899487890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P01AtanDown ^ 2) = (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanDown) := pow_two q11EdgeS004G033082P01AtanDown
  have hBridge10 : (q11EdgeS004G033082P01AtanDown ^ 2) = N3.frac (562508925899487890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56317982840358774797903550138423100529991356956505180335229211942242810368488790118135511875152587890625 : Int) * (562508925899487890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P01AtanP5 * (q11EdgeS004G033082P01AtanDown ^ 2)) = N3.frac (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P01AtanP5 * (q11EdgeS004G033082P01AtanDown ^ 2)) = q11EdgeS004G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P01AtanDown ^ 2) 5 q11EdgeS004G033082P01AtanP5 q11EdgeS004G033082P01AtanP6 q11EdgeS004G033082P01AtanP5_exact hBridge19
def q11EdgeS004G033082P01AtanSeries : QI := ⟨((-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125 : Rat) / (1001 * 2 ^ 507)), ((-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G033082P01AtanShifted : QI := ⟨((120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103 : Rat) / (477313995361328125 * 2 ^ 507)), ((120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G033082P01AtanPositive : QI := ⟨((194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Rat) / (477313995361328125 * 2 ^ 507)), ((194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G033082P01AtanValue : QI := ⟨((1066977020475 : Rat) / 1099511627776), ((1066977020477 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bbadb4f208058df4 : q11EdgeS004G033082P01AtanSeries.lo = N3.frac (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_266e4c884ca6ba6c : q11EdgeS004G033082P01AtanSeries.hi = N3.frac (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanSeries_exact : atser q11EdgeS004G033082P01AtanRatio = q11EdgeS004G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P01AtanRatio q11EdgeS004G033082P01AtanDown q11EdgeS004G033082P01AtanUp q11EdgeS004G033082P01AtanH0 q11EdgeS004G033082P01AtanP6 q11EdgeS004G033082P01AtanSeries
    q11EdgeS004G033082P01AtanDown_exact q11EdgeS004G033082P01AtanUp_exact q11EdgeS004G033082P01AtanH0_exact q11EdgeS004G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01AtanDown = N3.frac (-23717270625) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P01AtanUp = N3.frac (-47434541249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P01AtanH0 = N3.frac (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fab84cf01069fab
  have hBridge7 : q11EdgeS004G033082P01AtanP6 = N3.frac (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d257db0b2395c3b6
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23717270625 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23717270624 rfl
  have hBridge11 : q11EdgeS004G033082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-23717270625 : Int) * (194052756809849319744660686605639274228667120177371306189118865089469770523945248495935440387031911098974607106516754873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-4602401748786507981856273403024259318009886222286113269997069553619819385273057501260975052187790576045321916748306076419728505625 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) = N3.frac (-4602401748786507981856273403024259318009886222286113269997069553619819385273057501260975052187790576045321916748306076419728505625) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082P01AtanDown) = N3.frac (23717270625) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23717270625) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23717270625 : Int) * (31679368036356004615215078703223654460501489920389245965589188169848719575166528033826890581536872559809125959873199462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) = N3.frac (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat)) = N3.frac (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-4602401748786507981856273403024259318009886222286113269997069553619819385273057501260975052187790576045321916748306076419728505625 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) - (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat))) = N3.frac (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-4602401748786507981856273403024259318009886222286113269997069553619819385273057501260975052187790576045321916748306076419728505625 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (751348144947230200302805014185029472741202209657581451905568213398350547473959574819921518324573634917129538735025562345981597900390625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-18082877495629478313721464169087404287884326482762317977591941741006125581259381083615504866720015300197370504363344448125405832993910504702727439719201875 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) + (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat))) = N3.frac (-18082877495629478313721464169087404287884326482762317977591941741006125581259381083615504866720015300197370504363344448125405832993910504702727439719201875) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47434541249 : Int) * 549755813888 - (-23717270625 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G033082P01AtanUp - q11EdgeS004G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-18082877495629478313721464169087404287884326482762317977591941741006125581259381083615504866720015300197370504363344448125405832993910504702727439719201875 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) + (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P01AtanUp - q11EdgeS004G033082P01AtanDown)) = N3.frac (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082P01AtanSeries.lo = N3.frac (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbadb4f208058df4
  have hBridge53 : q11EdgeS004G033082P01AtanSeries.hi = N3.frac (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_266e4c884ca6ba6c
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) - (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat))) = q11EdgeS004G033082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082P01AtanDown * q11EdgeS004G033082P01AtanH0) + (((-q11EdgeS004G033082P01AtanDown) * q11EdgeS004G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P01AtanUp - q11EdgeS004G033082P01AtanDown)) = q11EdgeS004G033082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3ce0625cff46d0e9 : q11EdgeS004G033082P01AtanShifted.lo = N3.frac (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8e8fcf4618ac103 : q11EdgeS004G033082P01AtanShifted.hi = N3.frac (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanShifted_exact : atanS q11EdgeS004G033082P01AtanReduced = q11EdgeS004G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P01AtanReduced q11EdgeS004G033082P01AtanRatio q11EdgeS004G033082P01AtanIndex q11EdgeS004G033082P01AtanSeries q11EdgeS004G033082P01AtanShifted
    q11EdgeS004G033082P01AtanIndex_exact q11EdgeS004G033082P01AtanRatio_exact q11EdgeS004G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P01AtanSeries.lo = N3.frac (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbadb4f208058df4
  have hBridge9 : q11EdgeS004G033082P01AtanSeries.hi = N3.frac (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_266e4c884ca6ba6c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-18082877495629478429429078490960855134516298667256856779737082028273669174716885946961489177709789822465284326347684225363354798187847105983893516379358125 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P01AtanSeries.lo) = N3.frac (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-18082877495248024419816885528509648083413750375333808853958197097206074785777814053518021299124748404547156214430362666136571845015597098494845655833508947 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P01AtanSeries.hi) = N3.frac (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P01AtanShifted.lo = N3.frac (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ce0625cff46d0e9
  have hBridge21 : q11EdgeS004G033082P01AtanShifted.hi = N3.frac (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8e8fcf4618ac103
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P01AtanSeries.lo) = q11EdgeS004G033082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P01AtanSeries.hi) = q11EdgeS004G033082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c5e860acd95b1cc : q11EdgeS004G033082P01AtanPositive.lo = N3.frac (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e06c016cc03ac072 : q11EdgeS004G033082P01AtanPositive.hi = N3.frac (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P01AtanPositive_exact : atanP q11EdgeS004G033082P01AtanMagnitude = q11EdgeS004G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P01AtanMagnitude q11EdgeS004G033082P01AtanReduced q11EdgeS004G033082P01AtanShifted q11EdgeS004G033082P01AtanPositive
    q11EdgeS004G033082P01AtanReduced_exact q11EdgeS004G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01AtanMagnitude = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt7 : (1 : Int) * 199808206393750000000 < (291816834306393130103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92008627912643130102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082P01AtanShifted.lo = N3.frac (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ce0625cff46d0e9
  have hBridge24 : q11EdgeS004G033082P01AtanShifted.hi = N3.frac (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8e8fcf4618ac103
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (120072292220993652536247601895260930603710975647839741853955784715438312769637863485003112292743514603193585669619135868985859292643450391286676135806267678767758846761617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P01AtanShifted.hi) = N3.frac (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (120072292220811761090118944576068175897984543676576726798321238987163490441887663666461161442423280514636241355851295003338442337536645531997832575972473856650364934645103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P01AtanShifted.lo) = N3.frac (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082P01AtanPositive.lo = N3.frac (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5e860acd95b1cc
  have hBridge46 : q11EdgeS004G033082P01AtanPositive.hi = N3.frac (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e06c016cc03ac072
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P01AtanShifted.hi) = q11EdgeS004G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P01AtanShifted.lo) = q11EdgeS004G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082P01AtanValue_exact : atanI q11EdgeS004G033082P01AtanArgument = q11EdgeS004G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P01AtanArgument q11EdgeS004G033082P01AtanMagnitude q11EdgeS004G033082P01AtanPositive q11EdgeS004G033082P01AtanValue
    q11EdgeS004G033082P01AtanMagnitude_exact q11EdgeS004G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01AtanArgument = N3.frac (291816834306393130103) (199808206393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt7 : (0 : Int) * 199808206393750000000 ≤ (291816834306393130103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291816834306393130103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P01AtanPositive.lo = N3.frac (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c5e860acd95b1cc
  have hBridge10 : q11EdgeS004G033082P01AtanPositive.hi = N3.frac (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e06c016cc03ac072
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1066977020475 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73921898245851300626328047663859985164598956016307735745041498337465346611344703673883976438374068091525705712097787421222378136128545447048824613979055275377314578300928 rfl
  have hInt13 : (194073934157865084035651386655430780237888319245985216884756540678884294030827382454241217510043585975781523189943758749208438877112030503449431882566873382206157707765103 : Int) * 1099511627776 < ((1066977020475 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126069800881592425684902597265609421046879235395380976063599533123974468464404761013503313748285481548857446803264006467951600977789379262813349221284944724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P01AtanPositive.lo) = N3.frac (1066977020475) 1099511627776 := root129_rdn_cert (1066977020475 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1066977020477 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73921960229324190108537987484644896205922840728826355881109547106454377553072041617653193138713052450057512670824107163772500016499094564690365821605282920703299642458111 rfl
  have hInt17 : (194073934158046975482780002470260753575170904441895578971448477364217559917620787430090367435742567387775803954644897363057771594795644332184145337970256827872862489057937 : Int) * 1099511627776 ≤ (1066977020477 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126069738898119536202692657444824510005555350682862355927531484354985437522677423069734097047946497190325639844537686725401479097418830145171808013658717079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G033082P01AtanPositive.hi) = N3.frac (1066977020477) 1099511627776 := root129_rup_cert (1066977020477 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P01AtanValue.lo = N3.frac (1066977020475) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082P01AtanValue.hi = N3.frac (1066977020477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066977020475 : Int) * 1099511627776 = (1066977020475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P01AtanPositive.lo) = q11EdgeS004G033082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1066977020477 : Int) * 1099511627776 = (1066977020477 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P01AtanPositive.hi) = q11EdgeS004G033082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P01 : EV := ⟨⟨((328600366673 : Rat) / 1099511627776), ((328600366723 : Rat) / 1099511627776)⟩, ⟨((1199516136709 : Rat) / 2199023255552), ((149939517097 : Rat) / 274877906944)⟩, ⟨((1066977020475 : Rat) / 1099511627776), ((1066977020477 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082P01AtU_exact : edge q11EdgeS004G033082P01U q11EdgeS004G033082Y = q11EdgeS004G033082P01 := by
  refine q11Edge082_exact q11EdgeS004G033082P01U q11EdgeS004G033082Y q11EdgeS004G033082P01LogArgument q11EdgeS004G033082P01AtanArgument q11EdgeS004G033082P01LogValue q11EdgeS004G033082P01AtanValue q11EdgeS004G033082P01
    q11EdgeS004G033082P01LogArgument_exact q11EdgeS004G033082P01AtanArgument_exact q11EdgeS004G033082P01LogValue_exact q11EdgeS004G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P01U = N3.frac (291816834306393130103) (204973182965740422500) := rfl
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
  have hInt17 : 0 < (204973182965740422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204973182965740422499 rfl
  have hInt18 : (0 : Int) * 204973182965740422500 ≤ (291816834306393130103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291816834306393130103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P01LogValue.lo = N3.frac (1199516136709) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082P01LogValue.hi = N3.frac (149939517097) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1199516136709 : Int) * (2199023255552 : Int) = (1199516136709 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) = N3.frac (1199516136709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (149939517097 : Int) * (274877906944 : Int) = (149939517097 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) = N3.frac (149939517097) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P01AtanValue.lo = N3.frac (1066977020475) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082P01AtanValue.hi = N3.frac (1066977020477) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1199516136709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-999507118843 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-999507118843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (291816834306393130103 : Int) * (-999507118843 : Int) * (450740796106178254368113950720000 : Int) = (-291673003287468117764537981830829 : Int) * 204973182965740422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (-291673003287468117764537981830829) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (1066977020475 : Int) * (2817129975663614089800712192 : Int) = (2664884559055715245775390625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.lo) = N3.frac (2664884559055715245775390625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-291673003287468117764537981830829 : Int) * 2817129975663614089800712192 + (2664884559055715245775390625 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (134708526161446321559524518169171 : Int) * 450740796106178254368113950720000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.lo)) = N3.frac (134708526161446321559524518169171) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((149939517097 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-124938389847 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-124938389847) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (291816834306393130103 : Int) * (-124938389847 : Int) * (56342599513272281796014243840000 : Int) = (-36459125408489548733251205264241 : Int) * 204973182965740422500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (-36459125408489548733251205264241) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (1066977020477 : Int) * (2817129975663614089800712192 : Int) = (2664884559060710450935234375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.hi) = N3.frac (2664884559060710450935234375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36459125408489548733251205264241 : Int) * 2817129975663614089800712192 + (2664884559060710450935234375 : Int) * 56342599513272281796014243840000) * (56342599513272281796014243840000 : Int) = (16838565772724660285453482235759 : Int) * 56342599513272281796014243840000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.hi)) = N3.frac (16838565772724660285453482235759) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (328600366673 : Int) * 450740796106178254368113950720000 ≤ (134708526161446321559524518169171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107620966299017722728641195933696 rfl
  have hInt80 : (134708526161446321559524518169171 : Int) * 1099511627776 < ((328600366673 : Int)+1) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343119829807160531639472754786303 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.lo))) = N3.frac (328600366673) 1099511627776 := root129_rdn_cert (328600366673 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (56342599513272281796014243840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((328600366723 : Int)-1) * 56342599513272281796014243840000 < (16838565772724660285453482235759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49679988707573743607348392361983 rfl
  have hInt84 : (16838565772724660285453482235759 : Int) * 1099511627776 ≤ (328600366723 : Int) * 56342599513272281796014243840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6662610805698538188665851478016 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.hi))) = N3.frac (328600366723) 1099511627776 := root129_rup_cert (328600366723 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P01.g.lo = N3.frac (328600366673) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (328600366673 : Int) * 1099511627776 = (328600366673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.lo))) = q11EdgeS004G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P01.g.hi = N3.frac (328600366723) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (328600366723 : Int) * 1099511627776 = (328600366723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P01AtanValue.hi))) = q11EdgeS004G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P01.l.lo = N3.frac (1199516136709) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1199516136709 : Int) * 2199023255552 = (1199516136709 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.lo) = q11EdgeS004G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P01.l.hi = N3.frac (149939517097) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (149939517097 : Int) * 274877906944 = (149939517097 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P01LogValue.hi) = q11EdgeS004G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P01.a.lo = N3.frac (1066977020475) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1066977020475 : Int) * 1099511627776 = (1066977020475 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082P01AtanValue.lo = q11EdgeS004G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P01.a.hi = N3.frac (1066977020477) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1066977020477 : Int) * 1099511627776 = (1066977020477 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082P01AtanValue.hi = q11EdgeS004G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P01_exact : edge (q11EdgeS004G033082X - pinnedEdge 1) q11EdgeS004G033082Y = q11EdgeS004G033082P01 := by
  rw [q11EdgeS004G033082P01U_exact]
  exact q11EdgeS004G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
