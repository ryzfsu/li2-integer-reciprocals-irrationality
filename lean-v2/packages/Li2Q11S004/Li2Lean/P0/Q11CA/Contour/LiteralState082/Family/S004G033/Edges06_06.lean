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
def q11EdgeS004G033082P06U : Rat := ((327417189905610732081 : Rat) / 409946365931480845000)
def q11EdgeS004G033082P06LogArgument : Rat := ((266895293614836355792673328678284762590561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082P06AtanArgument : Rat := ((327417189905610732081 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082P06U_exact : q11EdgeS004G033082X - pinnedEdge 6 = q11EdgeS004G033082P06U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (32 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (327417189905610732081 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 6) = N3.frac (327417189905610732081) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P06U = N3.frac (327417189905610732081) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (327417189905610732081 : Int) * 409946365931480845000 = (327417189905610732081 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 6) = q11EdgeS004G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P06LogArgument_exact : q11EdgeS004G033082P06U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P06LogArgument := by
  have hBridge1 : q11EdgeS004G033082P06U = N3.frac (327417189905610732081) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327417189905610732081 : Int) * (327417189905610732081 : Int) * (168056022940427598817413414601914025000000 : Int) = (107202016245686762272517078678284762590561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082P06U * q11EdgeS004G033082P06U) = N3.frac (107202016245686762272517078678284762590561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06U ^ 2) = (q11EdgeS004G033082P06U * q11EdgeS004G033082P06U) := pow_two q11EdgeS004G033082P06U
  have hBridge8 : (q11EdgeS004G033082P06U ^ 2) = N3.frac (107202016245686762272517078678284762590561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((107202016245686762272517078678284762590561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P06U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P06LogArgument = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 = (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P06U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P06AtanArgument_exact : q11EdgeS004G033082P06U / q11EdgeS004G033082Y = q11EdgeS004G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P06U = N3.frac (327417189905610732081) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327417189905610732081 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (327417189905610732081 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P06U / q11EdgeS004G033082Y) = N3.frac (327417189905610732081) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P06AtanArgument = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327417189905610732081 : Int) * 399616412787500000000 = (327417189905610732081 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P06U / q11EdgeS004G033082Y) = q11EdgeS004G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P06LogK : Int := 1
def q11EdgeS004G033082P06LogDown : Rat := ((218271319285 : Rat) / 274877906944)
def q11EdgeS004G033082P06LogUp : Rat := ((873085277141 : Rat) / 1099511627776)
def q11EdgeS004G033082P06LogY : Rat := ((-56606587659 : Rat) / 493149226229)
theorem q11EdgeS004G033082P06LogK_exact : logRed q11EdgeS004G033082P06LogArgument = q11EdgeS004G033082P06LogK := by
  have hBridge1 : q11EdgeS004G033082P06LogArgument = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (30513375190671127210924415970541964267041 : Int) * 266895293614836355792673328678284762590561 + (-48459294038992403588430338333792961575550 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P06LogArgument.num = (266895293614836355792673328678284762590561 : Int) ∧ q11EdgeS004G033082P06LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (30513375190671127210924415970541964267041) (-48459294038992403588430338333792961575550) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 266895293614836355792673328678284762590561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (266895293614836355792673328678284762590561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 266895293614836355792673328678284762590561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (266895293614836355792673328678284762590561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (266895293614836355792673328678284762590561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (336112045880855197634826829203828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336112045880855197634826829203828049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (266895293614836355792673328678284762590561 : Int) * 3 ≤ (4 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543762302678911723161287330780457912228317 rfl
  have hBridge42 : (q11EdgeS004G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (336112045880855197634826829203828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336112045880855197634826829203828049999999 rfl
  have hInt45 : (2 : Int) * 336112045880855197634826829203828050000000 ≤ (266895293614836355792673328678284762590561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128461789082798672108366327627198187771683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 266895293614836355792673328678284762590561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G033082P06LogDown_exact : rdn (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK) = q11EdgeS004G033082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogArgument = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266895293614836355792673328678284762590561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK) = N3.frac (266895293614836355792673328678284762590561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (873085277140 : Int) * 336112045880855197634826829203828050000000 ≤ (266895293614836355792673328678284762590561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223325094253883698349483356449658723022336 rfl
  have hInt18 : (266895293614836355792673328678284762590561 : Int) * 1099511627776 < ((873085277140 : Int)+1) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112786951626971499285343472754169326977663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK)) = N3.frac (873085277140) 1099511627776 := root129_rdn_cert (873085277140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P06LogDown = N3.frac (218271319285) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (873085277140 : Int) * 274877906944 = (218271319285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK)) = q11EdgeS004G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P06LogUp_exact : rup (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK) = q11EdgeS004G033082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogArgument = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266895293614836355792673328678284762590561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (266895293614836355792673328678284762590561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK) = N3.frac (266895293614836355792673328678284762590561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((873085277141 : Int)-1) * 336112045880855197634826829203828050000000 < (266895293614836355792673328678284762590561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223325094253883698349483356449658723022335 rfl
  have hInt18 : (266895293614836355792673328678284762590561 : Int) * 1099511627776 ≤ (873085277141 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112786951626971499285343472754169326977664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK)) = N3.frac (873085277141) 1099511627776 := root129_rup_cert (873085277141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P06LogUp = N3.frac (873085277141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (873085277141 : Int) * 1099511627776 = (873085277141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P06LogArgument / pow2z q11EdgeS004G033082P06LogK)) = q11EdgeS004G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P06LogY_exact : logCoordinate q11EdgeS004G033082P06LogDown = q11EdgeS004G033082P06LogY := by
  have hBridge1 : q11EdgeS004G033082P06LogDown = N3.frac (218271319285) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((218271319285 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-56606587659 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P06LogDown - (1 : Rat)) = N3.frac (-56606587659) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((218271319285 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (493149226229 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P06LogDown + (1 : Rat)) = N3.frac (493149226229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56606587659 : Int) * 274877906944 * (493149226229 : Int) = (-56606587659 : Int) * 274877906944 * (493149226229 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P06LogDown - (1 : Rat)) / (q11EdgeS004G033082P06LogDown + (1 : Rat))) = N3.frac (-56606587659) (493149226229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P06LogDown = ((q11EdgeS004G033082P06LogDown - (1 : Rat)) / (q11EdgeS004G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P06LogDown = N3.frac (-56606587659) (493149226229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt23 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56606587659 : Int) * 493149226229 = (-56606587659 : Int) * 493149226229 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P06LogDown = q11EdgeS004G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P06LogH0 : Rat := ((328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972 : Rat) / 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385)
def q11EdgeS004G033082P06LogH1 : Rat := ((1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081 : Rat) / 4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955)
def q11EdgeS004G033082P06LogH2 : Rat := ((1118075060312281763876920113516601585717307776301137676335730194549035872 : Rat) / 5537718376667296091010181722381914455582423301567970387464231364985756585)
def q11EdgeS004G033082P06LogH3 : Rat := ((657327093392052403901057614917363050151883652231 : Rat) / 4554116637300222260562962488078821902371040815037)
def q11EdgeS004G033082P06LogH4 : Rat := ((2703996504530440097067380 : Rat) / 24076419773695880734483659)
def q11EdgeS004G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P06LogP1 : Rat := ((3204305766396051100281 : Rat) / 243196159330261421560441)
def q11EdgeS004G033082P06LogP2 : Rat := ((10267575444558984404678961514525790718278961 : Rat) / 59144371912989899487830681663361323407416114481)
def q11EdgeS004G033082P06LogP3 : Rat := ((32900451203906851607052637248164106426690949906715045802743488041 : Rat) / 14383684095239730106519952525667310274240060523553169837569432116846121)
def q11EdgeS004G033082P06LogP4 : Rat := ((105423105509710626230433791464606409178901625483646317361184605549242213733045815239521 : Rat) / 3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361)
def q11EdgeS004G033082P06LogP5 : Rat := ((337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401 : Rat) / 850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201)
def q11EdgeS004G033082P06LogP6 : Rat := ((1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681 : Rat) / 206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641)
theorem q11EdgeS004G033082P06LogH6_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 6 0 = q11EdgeS004G033082P06LogH6 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P06LogH5_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 5 1 = q11EdgeS004G033082P06LogH5 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 243196159330261421560441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH6)) = q11EdgeS004G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 5 0 q11EdgeS004G033082P06LogH6 q11EdgeS004G033082P06LogH5 q11EdgeS004G033082P06LogH6_exact hBridge32
theorem q11EdgeS004G033082P06LogH4_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 4 2 = q11EdgeS004G033082P06LogH4 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH4 = N3.frac (2703996504530440097067380) (24076419773695880734483659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2675157752632875637164851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (1 : Int) * (2675157752632875637164851 : Int) = (3204305766396051100281 : Int) * 243196159330261421560441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH5) = N3.frac (3204305766396051100281) (2675157752632875637164851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2675157752632875637164851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24076419773695880734483659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2675157752632875637164851 + (3204305766396051100281 : Int) * 9) * (24076419773695880734483659 : Int) = (2703996504530440097067380 : Int) * 9 * 2675157752632875637164851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH5)) = N3.frac (2703996504530440097067380) (24076419773695880734483659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24076419773695880734483659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24076419773695880734483659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2703996504530440097067380 : Int) * 24076419773695880734483659 = (2703996504530440097067380 : Int) * 24076419773695880734483659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH5)) = q11EdgeS004G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 4 1 q11EdgeS004G033082P06LogH5 q11EdgeS004G033082P06LogH4 q11EdgeS004G033082P06LogH5_exact hBridge32
theorem q11EdgeS004G033082P06LogH3_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 3 3 = q11EdgeS004G033082P06LogH3 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH3 = N3.frac (657327093392052403901057614917363050151883652231) (4554116637300222260562962488078821902371040815037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH4 = N3.frac (2703996504530440097067380) (24076419773695880734483659) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24076419773695880734483659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650588091042888894366137498296974557481577259291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (2703996504530440097067380 : Int) * (650588091042888894366137498296974557481577259291 : Int) = (962714621309072790702873802912641810043770420 : Int) * 243196159330261421560441 * 24076419773695880734483659 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH4) = N3.frac (962714621309072790702873802912641810043770420) (650588091042888894366137498296974557481577259291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650588091042888894366137498296974557481577259291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4554116637300222260562962488078821902371040815037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 650588091042888894366137498296974557481577259291 + (962714621309072790702873802912641810043770420 : Int) * 7) * (4554116637300222260562962488078821902371040815037 : Int) = (657327093392052403901057614917363050151883652231 : Int) * 7 * 650588091042888894366137498296974557481577259291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH4)) = N3.frac (657327093392052403901057614917363050151883652231) (4554116637300222260562962488078821902371040815037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4554116637300222260562962488078821902371040815037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4554116637300222260562962488078821902371040815037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657327093392052403901057614917363050151883652231 : Int) * 4554116637300222260562962488078821902371040815037 = (657327093392052403901057614917363050151883652231 : Int) * 4554116637300222260562962488078821902371040815037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH4)) = q11EdgeS004G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 3 2 q11EdgeS004G033082P06LogH4 q11EdgeS004G033082P06LogH3 q11EdgeS004G033082P06LogH4_exact hBridge32
theorem q11EdgeS004G033082P06LogH2_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 2 4 = q11EdgeS004G033082P06LogH2 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH2 = N3.frac (1118075060312281763876920113516601585717307776301137676335730194549035872) (5537718376667296091010181722381914455582423301567970387464231364985756585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH3 = N3.frac (657327093392052403901057614917363050151883652231) (4554116637300222260562962488078821902371040815037) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4554116637300222260562962488078821902371040815037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1107543675333459218202036344476382891116484660313594077492846272997151317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (657327093392052403901057614917363050151883652231 : Int) * (1107543675333459218202036344476382891116484660313594077492846272997151317 : Int) = (2106276995764509134976753808043738920164623197508719768576784310376911 : Int) * 243196159330261421560441 * 4554116637300222260562962488078821902371040815037 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH3) = N3.frac (2106276995764509134976753808043738920164623197508719768576784310376911) (1107543675333459218202036344476382891116484660313594077492846272997151317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1107543675333459218202036344476382891116484660313594077492846272997151317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5537718376667296091010181722381914455582423301567970387464231364985756585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1107543675333459218202036344476382891116484660313594077492846272997151317 + (2106276995764509134976753808043738920164623197508719768576784310376911 : Int) * 5) * (5537718376667296091010181722381914455582423301567970387464231364985756585 : Int) = (1118075060312281763876920113516601585717307776301137676335730194549035872 : Int) * 5 * 1107543675333459218202036344476382891116484660313594077492846272997151317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH3)) = N3.frac (1118075060312281763876920113516601585717307776301137676335730194549035872) (5537718376667296091010181722381914455582423301567970387464231364985756585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5537718376667296091010181722381914455582423301567970387464231364985756585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5537718376667296091010181722381914455582423301567970387464231364985756585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1118075060312281763876920113516601585717307776301137676335730194549035872 : Int) * 5537718376667296091010181722381914455582423301567970387464231364985756585 = (1118075060312281763876920113516601585717307776301137676335730194549035872 : Int) * 5537718376667296091010181722381914455582423301567970387464231364985756585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH3)) = q11EdgeS004G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 2 3 q11EdgeS004G033082P06LogH3 q11EdgeS004G033082P06LogH2 q11EdgeS004G033082P06LogH3_exact hBridge32
theorem q11EdgeS004G033082P06LogH1_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 1 5 = q11EdgeS004G033082P06LogH1 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH1 = N3.frac (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081) (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH2 = N3.frac (1118075060312281763876920113516601585717307776301137676335730194549035872) (5537718376667296091010181722381914455582423301567970387464231364985756585) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5537718376667296091010181722381914455582423301567970387464231364985756585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (1118075060312281763876920113516601585717307776301137676335730194549035872 : Int) * (1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985 : Int) = (3582654363022257074440890262103766649058502031781622688071605007318607014295137797713338280032 : Int) * 243196159330261421560441 * 5537718376667296091010181722381914455582423301567970387464231364985756585 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH2) = N3.frac (3582654363022257074440890262103766649058502031781622688071605007318607014295137797713338280032) (1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985 + (3582654363022257074440890262103766649058502031781622688071605007318607014295137797713338280032 : Int) * 3) * (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 : Int) = (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081 : Int) * 3 * 1346751840658096373528909500757849956308137282327964097257461143655775620374763919946189691253985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH2)) = N3.frac (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081) (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081 : Int) * 4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 = (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081 : Int) * 4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH2)) = q11EdgeS004G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 1 4 q11EdgeS004G033082P06LogH2 q11EdgeS004G033082P06LogH1 q11EdgeS004G033082P06LogH2_exact hBridge32
theorem q11EdgeS004G033082P06LogH0_exact : hsum (q11EdgeS004G033082P06LogY ^ 2) 0 6 = q11EdgeS004G033082P06LogH0 := by
  have hBridge1 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt2 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge6 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge8 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P06LogH0 = N3.frac (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972) (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P06LogH1 = N3.frac (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081) (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955) := rfl
  have hInt19 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3204305766396051100281 : Int) * (1357499803747163144752232171544161256255312788423308965321675958677731441417649333339329706094081 : Int) * (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) = (1449948149676180853925858572953730219907844446799851596695533998025698010022442000083919441578005584266878376983845587 : Int) * 243196159330261421560441 * 4040255521974289120586728502273549868924411846983892291772383430967326861124291759838569073761955 := rfl
  have hBridge23 : ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH1) = N3.frac (1449948149676180853925858572953730219907844446799851596695533998025698010022442000083919441578005584266878376983845587) (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 + (1449948149676180853925858572953730219907844446799851596695533998025698010022442000083919441578005584266878376983845587 : Int) * 1) * (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) = (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972 : Int) * 1 * 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH1)) = N3.frac (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972) (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972 : Int) * 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 = (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972 : Int) * 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P06LogY ^ 2) * q11EdgeS004G033082P06LogH1)) = q11EdgeS004G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 0 5 q11EdgeS004G033082P06LogH1 q11EdgeS004G033082P06LogH0 q11EdgeS004G033082P06LogH1_exact hBridge32
theorem q11EdgeS004G033082P06LogP0_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P06LogP0 := by
  have hBridge1 : q11EdgeS004G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P06LogP1_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P06LogP1 := by
  have hBridge1 : q11EdgeS004G033082P06LogP1 = N3.frac (3204305766396051100281) (243196159330261421560441) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3204305766396051100281 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 1 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP0 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3204305766396051100281 : Int) * 243196159330261421560441 = (3204305766396051100281 : Int) * 243196159330261421560441 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP0 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 0 q11EdgeS004G033082P06LogP0 q11EdgeS004G033082P06LogP1 q11EdgeS004G033082P06LogP0_exact hBridge19
theorem q11EdgeS004G033082P06LogP2_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P06LogP2 := by
  have hBridge1 : q11EdgeS004G033082P06LogP2 = N3.frac (10267575444558984404678961514525790718278961) (59144371912989899487830681663361323407416114481) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP1 = N3.frac (3204305766396051100281) (243196159330261421560441) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59144371912989899487830681663361323407416114481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3204305766396051100281 : Int) * (3204305766396051100281 : Int) * (59144371912989899487830681663361323407416114481 : Int) = (10267575444558984404678961514525790718278961 : Int) * 243196159330261421560441 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP1 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (10267575444558984404678961514525790718278961) (59144371912989899487830681663361323407416114481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59144371912989899487830681663361323407416114481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59144371912989899487830681663361323407416114481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10267575444558984404678961514525790718278961 : Int) * 59144371912989899487830681663361323407416114481 = (10267575444558984404678961514525790718278961 : Int) * 59144371912989899487830681663361323407416114481 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP1 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 1 q11EdgeS004G033082P06LogP1 q11EdgeS004G033082P06LogP2 q11EdgeS004G033082P06LogP1_exact hBridge19
theorem q11EdgeS004G033082P06LogP3_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P06LogP3 := by
  have hBridge1 : q11EdgeS004G033082P06LogP3 = N3.frac (32900451203906851607052637248164106426690949906715045802743488041) (14383684095239730106519952525667310274240060523553169837569432116846121) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP2 = N3.frac (10267575444558984404678961514525790718278961) (59144371912989899487830681663361323407416114481) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (59144371912989899487830681663361323407416114481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14383684095239730106519952525667310274240060523553169837569432116846121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10267575444558984404678961514525790718278961 : Int) * (3204305766396051100281 : Int) * (14383684095239730106519952525667310274240060523553169837569432116846121 : Int) = (32900451203906851607052637248164106426690949906715045802743488041 : Int) * 59144371912989899487830681663361323407416114481 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP2 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (32900451203906851607052637248164106426690949906715045802743488041) (14383684095239730106519952525667310274240060523553169837569432116846121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14383684095239730106519952525667310274240060523553169837569432116846121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14383684095239730106519952525667310274240060523553169837569432116846121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32900451203906851607052637248164106426690949906715045802743488041 : Int) * 14383684095239730106519952525667310274240060523553169837569432116846121 = (32900451203906851607052637248164106426690949906715045802743488041 : Int) * 14383684095239730106519952525667310274240060523553169837569432116846121 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP2 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 2 q11EdgeS004G033082P06LogP2 q11EdgeS004G033082P06LogP3 q11EdgeS004G033082P06LogP2_exact hBridge19
theorem q11EdgeS004G033082P06LogP4_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P06LogP4 := by
  have hBridge1 : q11EdgeS004G033082P06LogP4 = N3.frac (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521) (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP3 = N3.frac (32900451203906851607052637248164106426690949906715045802743488041) (14383684095239730106519952525667310274240060523553169837569432116846121) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (14383684095239730106519952525667310274240060523553169837569432116846121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32900451203906851607052637248164106426690949906715045802743488041 : Int) * (3204305766396051100281 : Int) * (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 : Int) = (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521 : Int) * 14383684095239730106519952525667310274240060523553169837569432116846121 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP3 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521) (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521 : Int) * 3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 = (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521 : Int) * 3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP3 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 3 q11EdgeS004G033082P06LogP3 q11EdgeS004G033082P06LogP4 q11EdgeS004G033082P06LogP3_exact hBridge19
theorem q11EdgeS004G033082P06LogP5_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P06LogP5 := by
  have hBridge1 : q11EdgeS004G033082P06LogP5 = N3.frac (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401) (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP4 = N3.frac (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521) (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105423105509710626230433791464606409178901625483646317361184605549242213733045815239521 : Int) * (3204305766396051100281 : Int) * (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 : Int) = (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401 : Int) * 3498056728982068502672492209760649237163992941111595057811587386118897715259127064795297899361 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP4 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401) (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401 : Int) * 850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 = (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401 : Int) * 850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP4 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 4 q11EdgeS004G033082P06LogP4 q11EdgeS004G033082P06LogP5 q11EdgeS004G033082P06LogP4_exact hBridge19
theorem q11EdgeS004G033082P06LogP6_exact : (q11EdgeS004G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P06LogP6 := by
  have hBridge1 : q11EdgeS004G033082P06LogP6 = N3.frac (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681) (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641) := rfl
  have hBridge2 : q11EdgeS004G033082P06LogP5 = N3.frac (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401) (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201) := rfl
  have hBridge3 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hInt4 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge8 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge10 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge9.trans hBridge8
  have hInt11 : (850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (337807864896145065553810689519760744409989678907928919968967248914623297904739447588912774913080929605405401 : Int) * (3204305766396051100281 : Int) * (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 : Int) = (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681 : Int) * 850713961607816227737515578830611232337819429860267446314071069275921287865182072510154412461758344081220401996778201 * 243196159330261421560441 := rfl
  have hBridge15 : (q11EdgeS004G033082P06LogP5 * (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681) (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681 : Int) * 206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 = (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681 : Int) * 206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 := rfl
  have hBridge19 : (q11EdgeS004G033082P06LogP5 * (q11EdgeS004G033082P06LogY ^ 2)) = q11EdgeS004G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06LogY ^ 2) 5 q11EdgeS004G033082P06LogP5 q11EdgeS004G033082P06LogP6 q11EdgeS004G033082P06LogP5_exact hBridge19
def q11EdgeS004G033082P06LogPositive : QI := ⟨((254294515481 : Rat) / 549755813888), ((508589030967 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P06LogPositive_exact : logPos q11EdgeS004G033082P06LogArgument q11EdgeS004G033082P06LogK = q11EdgeS004G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P06LogArgument q11EdgeS004G033082P06LogK q11EdgeS004G033082P06LogDown q11EdgeS004G033082P06LogUp q11EdgeS004G033082P06LogY q11EdgeS004G033082P06LogH0 q11EdgeS004G033082P06LogP6 q11EdgeS004G033082P06LogPositive
    q11EdgeS004G033082P06LogDown_exact q11EdgeS004G033082P06LogUp_exact q11EdgeS004G033082P06LogY_exact q11EdgeS004G033082P06LogH0_exact q11EdgeS004G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06LogDown = N3.frac (218271319285) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G033082P06LogUp = N3.frac (873085277141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P06LogY = N3.frac (-56606587659) (493149226229) := rfl
  have hBridge7 : q11EdgeS004G033082P06LogH0 = N3.frac (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972) (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385) := rfl
  have hBridge8 : q11EdgeS004G033082P06LogP6 = N3.frac (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681) (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (218271319285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218271319284 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (493149226229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493149226228 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56606587659 : Int) * 1 < (0 : Int) * 493149226229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56606587658 rfl
  have hBridge16 : q11EdgeS004G033082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082P06LogY) = N3.frac (56606587659) (493149226229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56606587659) (493149226229))
  have hInt18 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56606587659 : Int) * (328974823368685428532869356422739054669968324943002818427612895669255393838117539916493368239354968055536733145743452972 : Int) * (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) = (-18622142176623533385841848987138692959058355300639485220006729924820526922555968978828413389133213492852884865109017593384862072548 : Int) * 493149226229 * 327524875219009247678943497849785324450060480496202966830917361671229695828095097916409448797776962471269854768759607385 := rfl
  have hBridge22 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0) = N3.frac (-18622142176623533385841848987138692959058355300639485220006729924820526922555968978828413389133213492852884865109017593384862072548) (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18622142176623533385841848987138692959058355300639485220006729924820526922555968978828413389133213492852884865109017593384862072548 : Int) * (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) = (-37244284353247066771683697974277385918116710601278970440013459849641053845111937957656826778266426985705769730218035186769724145096 : Int) * 1 * 161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) = N3.frac (-37244284353247066771683697974277385918116710601278970440013459849641053845111937957656826778266426985705769730218035186769724145096) (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102027824968220312803694935830450250200409805225995778088764713527061091811854520124540727273496096295079048462772094111852814102306002687070861588846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56606587659 : Int) * (1082439689420655801302217224708580720450062714440613253874053444010934146501982490802616902467258408640103227501661282231110017681 : Int) * (102027824968220312803694935830450250200409805225995778088764713527061091811854520124540727273496096295079048462772094111852814102306002687070861588846789 : Int) = (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 493149226229 * 206890368151652373265544864411164007890490428183442936266022409050971439908905099620700731790980502755457053747403486351000408399559992746641 := rfl
  have hBridge32 : ((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) = N3.frac (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779) (102027824968220312803694935830450250200409805225995778088764713527061091811854520124540727273496096295079048462772094111852814102306002687070861588846789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (493149226229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56606587659 : Int) * (-56606587659 : Int) * (243196159330261421560441 : Int) = (3204305766396051100281 : Int) * 493149226229 * 493149226229 := rfl
  have hBridge37 : (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) = N3.frac (3204305766396051100281) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082P06LogY ^ 2) = (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogY) := pow_two q11EdgeS004G033082P06LogY
  have hBridge39 : (q11EdgeS004G033082P06LogY ^ 2) = N3.frac (3204305766396051100281) (243196159330261421560441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 243196159330261421560441 - (3204305766396051100281 : Int) * 1) * (243196159330261421560441 : Int) = (239991853563865370460160 : Int) * 1 * 243196159330261421560441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2)) = N3.frac (239991853563865370460160) (243196159330261421560441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (102027824968220312803694935830450250200409805225995778088764713527061091811854520124540727273496096295079048462772094111852814102306002687070861588846789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (243196159330261421560441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100683525992534001669559225981141174285322796541232954153120432862693520375209311320628923727732758200773441247806476047535730338312379766575460924784640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (239991853563865370460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 243196159330261421560441 * (100683525992534001669559225981141174285322796541232954153120432862693520375209311320628923727732758200773441247806476047535730338312379766575460924784640 : Int) = (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 102027824968220312803694935830450250200409805225995778088764713527061091811854520124540727273496096295079048462772094111852814102306002687070861588846789 * (239991853563865370460160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))) = N3.frac (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779) (100683525992534001669559225981141174285322796541232954153120432862693520375209311320628923727732758200773441247806476047535730338312379766575460924784640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100683525992534001669559225981141174285322796541232954153120432862693520375209311320628923727732758200773441247806476047535730338312379766575460924784640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * (50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 : Int) = (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 1 * 100683525992534001669559225981141174285322796541232954153120432862693520375209311320628923727732758200773441247806476047535730338312379766575460924784640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2)))) = N3.frac (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779) (50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G033082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G033082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((873085277141 : Int) * 274877906944 - (218271319285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (873085277140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (218271319285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (873085277140 : Int) = (1 : Int) * 1099511627776 * (218271319285 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) / q11EdgeS004G033082P06LogDown) = N3.frac (1) (873085277140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37244284353247066771683697974277385918116710601278970440013459849641053845111937957656826778266426985705769730218035186769724145096 : Int) * 50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 - (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165) * (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) = (-893832483664261269293517023876657456055184980162769297999704341058319817520630282093908975335793442605340750720067391197302061108286166890525006425443519 : Int) * 161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 * 50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) = N3.frac (-893832483664261269293517023876657456055184980162769297999704341058319817520630282093908975335793442605340750720067391197302061108286166890525006425443519) (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-893832483664261269293517023876657456055184980162769297999704341058319817520630282093908975335793442605340750720067391197302061108286166890525006425443519 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) * (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Int) = (170996174802995382225510870826063687749503574745638166832418208576114811930312016685655030100981438406600917129092393743083137558556486443393152114886694333547633747313 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogK : Rat) * L2.lo)) = N3.frac (170996174802995382225510870826063687749503574745638166832418208576114811930312016685655030100981438406600917129092393743083137558556486443393152114886694333547633747313) (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37244284353247066771683697974277385918116710601278970440013459849641053845111937957656826778266426985705769730218035186769724145096 : Int) * 50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 + (61273217164771087541680845681525975281633848977030059305138827624055792318440820082901494956107916486090846330381608940741668312732566398779 : Int) * 161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165) * (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) = (-893832483654825193850142276395238605820229979969397685257241711925328438066525690076869089043026612382100131581209400862423293331411949970364191200031553 : Int) * 161518638785004187404866400180832358026307040908954439065201049182409066788552126936505309796568103338028700522267006104022584101165 * 50341762996267000834779612990570587142661398270616477076560216431346760187604655660314461863866379100386720623903238023767865169156189883287730462392320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) = N3.frac (-893832483654825193850142276395238605820229979969397685257241711925328438066525690076869089043026612382100131581209400862423293331411949970364191200031553) (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873085277140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-893832483654825193850142276395238605820229979969397685257241711925328438066525690076869089043026612382100131581209400862423293331411949970364191200031553 : Int) * 873085277140 + (1 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) * (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) = (-893832483650385403313975683370426085500064069801195753427747353977558432831944349402624537795772014147817837713218477970567197901033649984700746524832577 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 * 873085277140 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) / q11EdgeS004G033082P06LogDown)) = N3.frac (-893832483650385403313975683370426085500064069801195753427747353977558432831944349402624537795772014147817837713218477970567197901033649984700746524832577) (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-893832483650385403313975683370426085500064069801195753427747353977558432831944349402624537795772014147817837713218477970567197901033649984700746524832577 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640) * (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Int) = (170996174804318687926138927948956442267955164383570703890479990912120867135045013564898703241933261349655795990554664901059730642442925407631737159617450008006438378127 : Int) * 3876315750712559064278030200273935209984927666837468734895136665213700534445558485844213563517711190729777488040549327830125618025026621013155245604208640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) / q11EdgeS004G033082P06LogDown)) + ((q11EdgeS004G033082P06LogK : Rat) * L2.hi)) = N3.frac (170996174804318687926138927948956442267955164383570703890479990912120867135045013564898703241933261349655795990554664901059730642442925407631737159617450008006438378127) (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (508589030962 : Int) * 369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 ≤ (170996174802995382225510870826063687749503574745638166832418208576114811930312016685655030100981438406600917129092393743083137558556486443393152114886694333547633747313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115445916004866443921415096861622498568422199712795826184519904281810464073758616347439191863235864053761546634213158066931170216641637194556922914714266341187296165888 rfl
  have hInt115 : (170996174802995382225510870826063687749503574745638166832418208576114811930312016685655030100981438406600917129092393743083137558556486443393152114886694333547633747313 : Int) * 1099511627776 < ((508589030962 : Int)+1) * 369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254228361368691511274777663632031295718775644490911748173002742165724148052168210686959226898752889334622079163110958432981627522866669405360989149285733658812703834111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogK : Rat) * L2.lo))) = N3.frac (508589030962) 1099511627776 := root129_rdn_cert (508589030962 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((508589030967 : Int)-1) * 369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 < (170996174804318687926138927948956442267955164383570703890479990912120867135045013564898703241933261349655795990554664901059730642442925407631737159617450008006438378127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91738811453449855864767849346093671277609118880918048592250851240166353725990471167075046928093661565102399961657000238042201160646505753808217933463293822655164055551 rfl
  have hInt119 : (170996174804318687926138927948956442267955164383570703890479990912120867135045013564898703241933261349655795990554664901059730642442925407631737159617450008006438378127 : Int) * 1099511627776 ≤ (508589030967 : Int) * 369674277373557955196192760493653794287197844203707574357522646447534612125926827034398418761988753388383625797324116499912797739508306599917912064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277935465920108099331424911147560123009588725322789525765271795207368258399936355867323371833895091823281225835667116261870596578861800846109694130536706177344835944448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) / q11EdgeS004G033082P06LogDown)) + ((q11EdgeS004G033082P06LogK : Rat) * L2.hi))) = N3.frac (508589030967) 1099511627776 := root129_rup_cert (508589030967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082P06LogPositive.lo = N3.frac (254294515481) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G033082P06LogPositive.hi = N3.frac (508589030967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (508589030962 : Int) * 549755813888 = (254294515481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogK : Rat) * L2.lo))) = q11EdgeS004G033082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (508589030967 : Int) * 1099511627776 = (508589030967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082P06LogY * q11EdgeS004G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P06LogY) * q11EdgeS004G033082P06LogP6) / ((1 : Rat) - (q11EdgeS004G033082P06LogY ^ 2))))) + ((q11EdgeS004G033082P06LogUp - q11EdgeS004G033082P06LogDown) / q11EdgeS004G033082P06LogDown)) + ((q11EdgeS004G033082P06LogK : Rat) * L2.hi))) = q11EdgeS004G033082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082P06LogValue : QI := ⟨((254294515481 : Rat) / 549755813888), ((508589030967 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P06LogValue_exact : logI q11EdgeS004G033082P06LogArgument = q11EdgeS004G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P06LogArgument q11EdgeS004G033082P06LogK q11EdgeS004G033082P06LogPositive q11EdgeS004G033082P06LogValue q11EdgeS004G033082P06LogK_exact q11EdgeS004G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06LogArgument = N3.frac (266895293614836355792673328678284762590561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (266895293614836355792673328678284762590561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266895293614836355792673328678284762590560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P06LogPositive.lo = N3.frac (254294515481) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P06LogPositive.hi = N3.frac (508589030967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082P06LogValue.lo = N3.frac (254294515481) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P06LogValue.hi = N3.frac (508589030967) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (254294515481 : Int) * 549755813888 = (254294515481 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P06LogPositive.lo = q11EdgeS004G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (508589030967 : Int) * 1099511627776 = (508589030967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082P06LogPositive.hi = q11EdgeS004G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P06AtanMagnitude : Rat := ((327417189905610732081 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P06AtanReduced : Rat := ((327417189905610732081 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P06AtanRatio : Rat := ((110819521259942928324 : Rat) / 2580717220866832196243)
def q11EdgeS004G033082P06AtanDown : Rat := ((47214530605 : Rat) / 1099511627776)
def q11EdgeS004G033082P06AtanUp : Rat := ((23607265303 : Rat) / 549755813888)
def q11EdgeS004G033082P06AtanIndex : Nat := 3
theorem q11EdgeS004G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P06AtanArgument = q11EdgeS004G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P06AtanArgument = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (327417189905610732081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327417189905610732081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P06AtanMagnitude = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327417189905610732081 : Int) * 399616412787500000000 = (327417189905610732081 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P06AtanArgument = q11EdgeS004G033082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P06AtanMagnitude = q11EdgeS004G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P06AtanMagnitude = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (327417189905610732081 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72199222881889267919 rfl
  have hBridge6 : q11EdgeS004G033082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P06AtanReduced = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (327417189905610732081 : Int) * 399616412787500000000 = (327417189905610732081 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P06AtanMagnitude = q11EdgeS004G033082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P06AtanIndex_exact : atIdx q11EdgeS004G033082P06AtanReduced = q11EdgeS004G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P06AtanReduced = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt12 : (1 : Int) * 399616412787500000000 ≤ (327417189905610732081 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219721106457385856648 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt24 : (3 : Int) * 399616412787500000000 ≤ (327417189905610732081 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1420488280882385856648 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt36 : (5 : Int) * 399616412787500000000 ≤ (327417189905610732081 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621255455307385856648 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P06AtanIndex]
theorem q11EdgeS004G033082P06AtanRatio_exact : (q11EdgeS004G033082P06AtanReduced - (q11EdgeS004G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P06AtanReduced * ((q11EdgeS004G033082P06AtanIndex : Rat) / 4)) = q11EdgeS004G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P06AtanReduced = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((327417189905610732081 : Int) * 4 - (3 : Int) * 399616412787500000000) * (399616412787500000000 : Int) = (27704880314985732081 : Int) * 399616412787500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P06AtanReduced - ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (27704880314985732081) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327417189905610732081 : Int) * (3 : Int) * (1598465651150000000000 : Int) = (982251569716832196243 : Int) * 399616412787500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P06AtanReduced * ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (982251569716832196243) (1598465651150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1598465651150000000000 + (982251569716832196243 : Int) * 1) * (1598465651150000000000 : Int) = (2580717220866832196243 : Int) * 1 * 1598465651150000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P06AtanReduced * ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2580717220866832196243) (1598465651150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1598465651150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2580717220866832196243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2580717220866832196243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27704880314985732081 : Int) * 1598465651150000000000 * (2580717220866832196243 : Int) = (110819521259942928324 : Int) * 399616412787500000000 * (2580717220866832196243 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P06AtanReduced - ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P06AtanReduced * ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (110819521259942928324) (2580717220866832196243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P06AtanRatio = N3.frac (110819521259942928324) (2580717220866832196243) := rfl
  have hInt35 : (2580717220866832196243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2580717220866832196243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (110819521259942928324 : Int) * 2580717220866832196243 = (110819521259942928324 : Int) * 2580717220866832196243 := rfl
  have hBridge38 : ((q11EdgeS004G033082P06AtanReduced - ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P06AtanReduced * ((q11EdgeS004G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P06AtanDown_exact : rdn q11EdgeS004G033082P06AtanRatio = q11EdgeS004G033082P06AtanDown := by
  have hBridge1 : q11EdgeS004G033082P06AtanRatio = N3.frac (110819521259942928324) (2580717220866832196243) := rfl
  have hInt2 : 0 < (2580717220866832196243 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47214530605 : Int) * 2580717220866832196243 ≤ (110819521259942928324 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2409294187466846010409 rfl
  have hInt4 : (110819521259942928324 : Int) * 1099511627776 < ((47214530605 : Int)+1) * 2580717220866832196243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171423033399986185833 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P06AtanRatio) = N3.frac (47214530605) 1099511627776 := root129_rdn_cert (47214530605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47214530605 : Int) * 1099511627776 = (47214530605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P06AtanRatio) = q11EdgeS004G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P06AtanUp_exact : rup q11EdgeS004G033082P06AtanRatio = q11EdgeS004G033082P06AtanUp := by
  have hBridge1 : q11EdgeS004G033082P06AtanRatio = N3.frac (110819521259942928324) (2580717220866832196243) := rfl
  have hInt2 : 0 < (2580717220866832196243 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47214530606 : Int)-1) * 2580717220866832196243 < (110819521259942928324 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2409294187466846010408 rfl
  have hInt4 : (110819521259942928324 : Int) * 1099511627776 ≤ (47214530606 : Int) * 2580717220866832196243 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171423033399986185834 rfl
  have hBridge5 : (rup q11EdgeS004G033082P06AtanRatio) = N3.frac (47214530606) 1099511627776 := root129_rup_cert (47214530606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P06AtanUp = N3.frac (23607265303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47214530606 : Int) * 549755813888 = (23607265303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P06AtanRatio) = q11EdgeS004G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P06AtanH0 : Rat := ((162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G033082P06AtanH1 : Rat := ((44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G033082P06AtanH2 : Rat := ((111164965172565750281044992772098262319822844852960804736966199544373062263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G033082P06AtanH3 : Rat := ((13134678534240060524793851842246865644582787152109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G033082P06AtanH4 : Rat := ((1207101918968969689706701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P06AtanP1 : Rat := ((2229211900250481666025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082P06AtanP2 : Rat := ((4969385696218363421332252460014659639300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082P06AtanP3 : Rat := ((11077813730944500745668151249643175063629037569812846115823765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082P06AtanP4 : Rat := ((24694794197779668541043915860291249932417415912882414047317155576599424429039125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082P06AtanP5 : Rat := ((55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082P06AtanP6 : Rat := ((122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082P06AtanH6_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 6 0 = q11EdgeS004G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P06AtanH5_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 5 1 = q11EdgeS004G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2229211900250481666025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH6)) = q11EdgeS004G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 5 0 q11EdgeS004G033082P06AtanH6 q11EdgeS004G033082P06AtanH5 q11EdgeS004G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7cd8efe9d041985c : q11EdgeS004G033082P06AtanH4 = N3.frac (1207101918968969689706701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanH4_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 4 2 = q11EdgeS004G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH4 = N3.frac (1207101918968969689706701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cd8efe9d041985c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2229211900250481666025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-202655627295498333275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH5) = N3.frac (-202655627295498333275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-202655627295498333275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207101918968969689706701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH5)) = N3.frac (1207101918968969689706701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207101918968969689706701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207101918968969689706701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH5)) = q11EdgeS004G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 4 1 q11EdgeS004G033082P06AtanH5 q11EdgeS004G033082P06AtanH4 q11EdgeS004G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_317b1c990b610623 : q11EdgeS004G033082P06AtanH3 = N3.frac (13134678534240060524793851842246865644582787152109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanH3_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 3 3 = q11EdgeS004G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH3 = N3.frac (13134678534240060524793851842246865644582787152109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_317b1c990b610623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH4 = N3.frac (1207101918968969689706701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cd8efe9d041985c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2229211900250481666025 : Int) * (1207101918968969689706701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2690885962580819862758807457097361760086533525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH4) = N3.frac (-2690885962580819862758807457097361760086533525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2690885962580819862758807457097361760086533525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13134678534240060524793851842246865644582787152109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH4)) = N3.frac (13134678534240060524793851842246865644582787152109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13134678534240060524793851842246865644582787152109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13134678534240060524793851842246865644582787152109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH4)) = q11EdgeS004G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 3 2 q11EdgeS004G033082P06AtanH4 q11EdgeS004G033082P06AtanH3 q11EdgeS004G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c808ac185130d9aa : q11EdgeS004G033082P06AtanH2 = N3.frac (111164965172565750281044992772098262319822844852960804736966199544373062263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanH2_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 2 4 = q11EdgeS004G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH2 = N3.frac (111164965172565750281044992772098262319822844852960804736966199544373062263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c808ac185130d9aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH3 = N3.frac (13134678534240060524793851842246865644582787152109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_317b1c990b610623
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2229211900250481666025 : Int) * (13134678534240060524793851842246865644582787152109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-29279981694492496540549954941120835461728130040637924938998227412396725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH3) = N3.frac (-29279981694492496540549954941120835461728130040637924938998227412396725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-29279981694492496540549954941120835461728130040637924938998227412396725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111164965172565750281044992772098262319822844852960804736966199544373062263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH3)) = N3.frac (111164965172565750281044992772098262319822844852960804736966199544373062263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111164965172565750281044992772098262319822844852960804736966199544373062263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111164965172565750281044992772098262319822844852960804736966199544373062263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH3)) = q11EdgeS004G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 2 3 q11EdgeS004G033082P06AtanH3 q11EdgeS004G033082P06AtanH2 q11EdgeS004G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8026f5e6182e3c24 : q11EdgeS004G033082P06AtanH1 = N3.frac (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanH1_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 1 5 = q11EdgeS004G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH1 = N3.frac (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8026f5e6182e3c24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH2 = N3.frac (111164965172565750281044992772098262319822844852960804736966199544373062263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c808ac185130d9aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2229211900250481666025 : Int) * (111164965172565750281044992772098262319822844852960804736966199544373062263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-49562052650722781947793842615445139220041989503790136742969228089326202800421538049953459342915 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH2) = N3.frac (-49562052650722781947793842615445139220041989503790136742969228089326202800421538049953459342915) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-49562052650722781947793842615445139220041989503790136742969228089326202800421538049953459342915 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH2)) = N3.frac (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH2)) = q11EdgeS004G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 1 4 q11EdgeS004G033082P06AtanH2 q11EdgeS004G033082P06AtanH1 q11EdgeS004G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bbfc549b91f279b1 : q11EdgeS004G033082P06AtanH0 = N3.frac (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanH0_exact : hsum (-q11EdgeS004G033082P06AtanDown ^ 2) 0 6 = q11EdgeS004G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge8 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (-2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P06AtanH0 = N3.frac (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbfc549b91f279b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P06AtanH1 = N3.frac (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8026f5e6182e3c24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2229211900250481666025 : Int) * (44806165701688388948347661986945149267436752979985918032144904536177288038593030012432250366325181 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-99882437786798729768636214257656091439649875029144936477425259946141136197795508753444207114858309289050947893789675525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH1) = N3.frac (-99882437786798729768636214257656091439649875029144936477425259946141136197795508753444207114858309289050947893789675525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-99882437786798729768636214257656091439649875029144936477425259946141136197795508753444207114858309289050947893789675525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH1)) = N3.frac (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P06AtanDown ^ 2)) * q11EdgeS004G033082P06AtanH1)) = q11EdgeS004G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P06AtanDown ^ 2) 0 5 q11EdgeS004G033082P06AtanH1 q11EdgeS004G033082P06AtanH0 q11EdgeS004G033082P06AtanH1_exact hBridge33
theorem q11EdgeS004G033082P06AtanP0_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fbde5230c1a6e92 : q11EdgeS004G033082P06AtanP1 = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP1_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP1 = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fbde5230c1a6e92
  have hBridge2 : q11EdgeS004G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP0 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2229211900250481666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2229211900250481666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP0 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 0 q11EdgeS004G033082P06AtanP0 q11EdgeS004G033082P06AtanP1 q11EdgeS004G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe6dfbb8dc2f83b4 : q11EdgeS004G033082P06AtanP2 = N3.frac (4969385696218363421332252460014659639300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP2_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP2 = N3.frac (4969385696218363421332252460014659639300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe6dfbb8dc2f83b4
  have hBridge2 : q11EdgeS004G033082P06AtanP1 = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fbde5230c1a6e92
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2229211900250481666025 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4969385696218363421332252460014659639300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP1 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (4969385696218363421332252460014659639300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4969385696218363421332252460014659639300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4969385696218363421332252460014659639300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP1 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 1 q11EdgeS004G033082P06AtanP1 q11EdgeS004G033082P06AtanP2 q11EdgeS004G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1485546eb3ac137e : q11EdgeS004G033082P06AtanP3 = N3.frac (11077813730944500745668151249643175063629037569812846115823765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP3_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP3 = N3.frac (11077813730944500745668151249643175063629037569812846115823765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1485546eb3ac137e
  have hBridge2 : q11EdgeS004G033082P06AtanP2 = N3.frac (4969385696218363421332252460014659639300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe6dfbb8dc2f83b4
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4969385696218363421332252460014659639300625 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11077813730944500745668151249643175063629037569812846115823765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP2 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (11077813730944500745668151249643175063629037569812846115823765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11077813730944500745668151249643175063629037569812846115823765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11077813730944500745668151249643175063629037569812846115823765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP2 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 2 q11EdgeS004G033082P06AtanP2 q11EdgeS004G033082P06AtanP3 q11EdgeS004G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2509fae47ff3b593 : q11EdgeS004G033082P06AtanP4 = N3.frac (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP4_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP4 = N3.frac (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2509fae47ff3b593
  have hBridge2 : q11EdgeS004G033082P06AtanP3 = N3.frac (11077813730944500745668151249643175063629037569812846115823765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1485546eb3ac137e
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11077813730944500745668151249643175063629037569812846115823765625 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP3 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP3 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 3 q11EdgeS004G033082P06AtanP3 q11EdgeS004G033082P06AtanP4 q11EdgeS004G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12f753c90dbdd965 : q11EdgeS004G033082P06AtanP5 = N3.frac (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP5_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP5 = N3.frac (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12f753c90dbdd965
  have hBridge2 : q11EdgeS004G033082P06AtanP4 = N3.frac (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2509fae47ff3b593
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24694794197779668541043915860291249932417415912882414047317155576599424429039125390625 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP4 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP4 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 4 q11EdgeS004G033082P06AtanP4 q11EdgeS004G033082P06AtanP5 q11EdgeS004G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d2e25274516d8fd : q11EdgeS004G033082P06AtanP6 = N3.frac (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanP6_exact : (q11EdgeS004G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P06AtanP6 = N3.frac (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d2e25274516d8fd
  have hBridge2 : q11EdgeS004G033082P06AtanP5 = N3.frac (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12f753c90dbdd965
  have hBridge3 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47214530605 : Int) * (47214530605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2229211900250481666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P06AtanDown ^ 2) = (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanDown) := pow_two q11EdgeS004G033082P06AtanDown
  have hBridge10 : (q11EdgeS004G033082P06AtanDown ^ 2) = N3.frac (2229211900250481666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55049929099926983882555090390392952952594772745048423688590699616002662780755467221415202955252628916015625 : Int) * (2229211900250481666025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P06AtanP5 * (q11EdgeS004G033082P06AtanDown ^ 2)) = N3.frac (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P06AtanP5 * (q11EdgeS004G033082P06AtanDown ^ 2)) = q11EdgeS004G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P06AtanDown ^ 2) 5 q11EdgeS004G033082P06AtanP5 q11EdgeS004G033082P06AtanP6 q11EdgeS004G033082P06AtanP5_exact hBridge19
def q11EdgeS004G033082P06AtanSeries : QI := ⟨((120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245 : Rat) / (819 * 2 ^ 520)), ((120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G033082P06AtanShifted : QI := ⟨((920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Rat) / (390529632568359375 * 2 ^ 520)), ((920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G033082P06AtanPositive : QI := ⟨((920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Rat) / (390529632568359375 * 2 ^ 520)), ((920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G033082P06AtanValue : QI := ⟨((754722493693 : Rat) / 1099511627776), ((754722493695 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_082198845112f836 : q11EdgeS004G033082P06AtanSeries.lo = N3.frac (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d766e06abf83422d : q11EdgeS004G033082P06AtanSeries.hi = N3.frac (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanSeries_exact : atser q11EdgeS004G033082P06AtanRatio = q11EdgeS004G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P06AtanRatio q11EdgeS004G033082P06AtanDown q11EdgeS004G033082P06AtanUp q11EdgeS004G033082P06AtanH0 q11EdgeS004G033082P06AtanP6 q11EdgeS004G033082P06AtanSeries
    q11EdgeS004G033082P06AtanDown_exact q11EdgeS004G033082P06AtanUp_exact q11EdgeS004G033082P06AtanH0_exact q11EdgeS004G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06AtanDown = N3.frac (47214530605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P06AtanUp = N3.frac (23607265303) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082P06AtanH0 = N3.frac (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbfc549b91f279b1
  have hBridge7 : q11EdgeS004G033082P06AtanP6 = N3.frac (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d2e25274516d8fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47214530605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47214530605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (47214530605 : Int) * (162581859881688442418554271621932091991331815073211936371854114202114659050863199752914213049533825071172848886389302407163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (7676226199201800643645610877347195746556411377484365285480218735590907725476120796402196549966705164805606776991467886447597634723615 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) = N3.frac (7676226199201800643645610877347195746556411377484365285480218735590907725476120796402196549966705164805606776991467886447597634723615) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47214530605 : Int) * (122717957057502519557607849532595338372894497791042993686734273548136840526683853244198594006511685480361313851582183554931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) = N3.frac (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat)) = N3.frac (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((7676226199201800643645610877347195746556411377484365285480218735590907725476120796402196549966705164805606776991467886447597634723615 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) - ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat))) = N3.frac (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((7676226199201800643645610877347195746556411377484365285480218735590907725476120796402196549966705164805606776991467886447597634723615 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5794070739274528454517286872344957548687358168391304320293137140940948797775119108157543055418415543402653379303537433127047644971923828125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (120639844642425245684901696875508077919709678480642562626359307695616087871391002882389997153125139965702580983621663307480175205718090830737029502784917272995 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) + ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat))) = N3.frac (120639844642425245684901696875508077919709678480642562626359307695616087871391002882389997153125139965702580983621663307480175205718090830737029502784917272995) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23607265303 : Int) * 1099511627776 - (47214530605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G033082P06AtanUp - q11EdgeS004G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((120639844642425245684901696875508077919709678480642562626359307695616087871391002882389997153125139965702580983621663307480175205718090830737029502784917272995 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) + ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P06AtanUp - q11EdgeS004G033082P06AtanDown)) = N3.frac (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P06AtanSeries.lo = N3.frac (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_082198845112f836
  have hBridge52 : q11EdgeS004G033082P06AtanSeries.hi = N3.frac (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d766e06abf83422d
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) - ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat))) = q11EdgeS004G033082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanH0) + ((q11EdgeS004G033082P06AtanDown * q11EdgeS004G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P06AtanUp - q11EdgeS004G033082P06AtanDown)) = q11EdgeS004G033082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbfacf25f51440c6 : q11EdgeS004G033082P06AtanShifted.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0d63616e8b752fe : q11EdgeS004G033082P06AtanShifted.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanShifted_exact : atanS q11EdgeS004G033082P06AtanReduced = q11EdgeS004G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P06AtanReduced q11EdgeS004G033082P06AtanRatio q11EdgeS004G033082P06AtanIndex q11EdgeS004G033082P06AtanSeries q11EdgeS004G033082P06AtanShifted
    q11EdgeS004G033082P06AtanIndex_exact q11EdgeS004G033082P06AtanRatio_exact q11EdgeS004G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P06AtanSeries.lo = N3.frac (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_082198845112f836
  have hBridge9 : q11EdgeS004G033082P06AtanSeries.hi = N3.frac (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d766e06abf83422d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (120639844642425244954848783726917492650531532565177911491752178478311743514455723123830448633460132337852156000901304838745849413472374256729026236322514929245 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P06AtanSeries.lo) = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (120639844644981957747610494513009606050910281685050664505201919068169737421324182336483385196003670664111580908001561564068607229869462722818366608450768927139 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P06AtanSeries.hi) = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P06AtanShifted.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbfacf25f51440c6
  have hBridge21 : q11EdgeS004G033082P06AtanShifted.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d63616e8b752fe
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P06AtanSeries.lo) = q11EdgeS004G033082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P06AtanSeries.hi) = q11EdgeS004G033082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c5823291ce0963a : q11EdgeS004G033082P06AtanPositive.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712a00a47b5bde5c : q11EdgeS004G033082P06AtanPositive.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P06AtanPositive_exact : atanP q11EdgeS004G033082P06AtanMagnitude = q11EdgeS004G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P06AtanMagnitude q11EdgeS004G033082P06AtanReduced q11EdgeS004G033082P06AtanShifted q11EdgeS004G033082P06AtanPositive
    q11EdgeS004G033082P06AtanReduced_exact q11EdgeS004G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06AtanMagnitude = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hInt5 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (327417189905610732081 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72199222881889267919 rfl
  have hBridge8 : q11EdgeS004G033082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P06AtanShifted.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbfacf25f51440c6
  have hBridge10 : q11EdgeS004G033082P06AtanShifted.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d63616e8b752fe
  have hBridge11 : q11EdgeS004G033082P06AtanPositive.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c5823291ce0963a
  have hBridge12 : q11EdgeS004G033082P06AtanPositive.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712a00a47b5bde5c
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G033082P06AtanShifted.lo = q11EdgeS004G033082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G033082P06AtanShifted.hi = q11EdgeS004G033082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G033082P06AtanValue_exact : atanI q11EdgeS004G033082P06AtanArgument = q11EdgeS004G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P06AtanArgument q11EdgeS004G033082P06AtanMagnitude q11EdgeS004G033082P06AtanPositive q11EdgeS004G033082P06AtanValue
    q11EdgeS004G033082P06AtanMagnitude_exact q11EdgeS004G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06AtanArgument = N3.frac (327417189905610732081) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (327417189905610732081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327417189905610732081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P06AtanPositive.lo = N3.frac (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c5823291ce0963a
  have hBridge10 : q11EdgeS004G033082P06AtanPositive.hi = N3.frac (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712a00a47b5bde5c
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (754722493693 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258186120669049759566999152267022581216045275204029858188816354184343003767108376702130268199761789305504582152837153478256364054301543520478838557705003577434490004668678144 rfl
  have hInt13 : (920108844577336309628071613542844284120444828073075628500518966870586007234604543502913590571667029837061084980256374784942943826322139205373739685398126170449436449032359169 : Int) * 1099511627776 < ((754722493693 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1082267333264420336203402028583879271616669642650605173104591461051023785860605853522568834607695963047783514997398695600018102501238524934859193490144468422565509995331321855 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P06AtanPositive.lo) = N3.frac (754722493693) 1099511627776 := root129_rdn_cert (754722493693 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((754722493695 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 258186504900875647507611056882626762061103946230645197226584337397034483410414942408237213706723131413630527810933444766720060450172588047298771135824193150685917683610812415 rfl
  have hInt17 : (920108844578555445291854136425265585999690508642293588636895144823002750261345329101281957049702421873310061249001378659524262040696633699552293183768362549851239019654427391 : Int) * 1099511627776 ≤ (754722493695 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1082266949032594448262790123968275090771610971623989834066823477838332306217299287816461889100734620939657569339302404311554406105367480408039260912025278849314082316389187584 rfl
  have hBridge18 : (rup q11EdgeS004G033082P06AtanPositive.hi) = N3.frac (754722493695) 1099511627776 := root129_rup_cert (754722493695 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P06AtanValue.lo = N3.frac (754722493693) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082P06AtanValue.hi = N3.frac (754722493695) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754722493693 : Int) * 1099511627776 = (754722493693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P06AtanPositive.lo) = q11EdgeS004G033082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (754722493695 : Int) * 1099511627776 = (754722493695 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P06AtanPositive.hi) = q11EdgeS004G033082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P06 : EV := ⟨⟨((60644235143 : Rat) / 1099511627776), ((15161058787 : Rat) / 274877906944)⟩, ⟨((254294515481 : Rat) / 1099511627776), ((508589030967 : Rat) / 2199023255552)⟩, ⟨((754722493693 : Rat) / 1099511627776), ((754722493695 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082P06AtU_exact : edge q11EdgeS004G033082P06U q11EdgeS004G033082Y = q11EdgeS004G033082P06 := by
  refine q11Edge082_exact q11EdgeS004G033082P06U q11EdgeS004G033082Y q11EdgeS004G033082P06LogArgument q11EdgeS004G033082P06AtanArgument q11EdgeS004G033082P06LogValue q11EdgeS004G033082P06AtanValue q11EdgeS004G033082P06
    q11EdgeS004G033082P06LogArgument_exact q11EdgeS004G033082P06AtanArgument_exact q11EdgeS004G033082P06LogValue_exact q11EdgeS004G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P06U = N3.frac (327417189905610732081) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (327417189905610732081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327417189905610732081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P06LogValue.lo = N3.frac (254294515481) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P06LogValue.hi = N3.frac (508589030967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (254294515481 : Int) * (1099511627776 : Int) = (254294515481 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) = N3.frac (254294515481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (508589030967 : Int) * (2199023255552 : Int) = (508589030967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) = N3.frac (508589030967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P06AtanValue.lo = N3.frac (754722493693) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082P06AtanValue.hi = N3.frac (754722493695) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((254294515481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-845217112295 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-845217112295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90148159221235650873622790144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (327417189905610732081 : Int) * (-845217112295 : Int) * (90148159221235650873622790144000 : Int) = (-55347722353552785317572747207179 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (-55347722353552785317572747207179) (90148159221235650873622790144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (754722493693 : Int) * (2817129975663614089800712192 : Int) = (1884996847372707833120234375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.lo) = N3.frac (1884996847372707833120234375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90148159221235650873622790144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90148159221235650873622790144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55347722353552785317572747207179 : Int) * 2817129975663614089800712192 + (1884996847372707833120234375 : Int) * 90148159221235650873622790144000) * (90148159221235650873622790144000 : Int) = (4972176762373865342274752792821 : Int) * 90148159221235650873622790144000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.lo)) = N3.frac (4972176762373865342274752792821) (90148159221235650873622790144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((508589030967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1690434224585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1690434224585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (327417189905610732081 : Int) * (-1690434224585 : Int) * (180296318442471301747245580288000 : Int) = (-110695444706778153445239883682277 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (-110695444706778153445239883682277) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (754722493695 : Int) * (2817129975663614089800712192 : Int) = (1884996847377703038280078125 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.hi) = N3.frac (1884996847377703038280078125) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-110695444706778153445239883682277 : Int) * 2817129975663614089800712192 + (1884996847377703038280078125 : Int) * 180296318442471301747245580288000) * (180296318442471301747245580288000 : Int) = (9944353525394841004685116317723 : Int) * 180296318442471301747245580288000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.hi)) = N3.frac (9944353525394841004685116317723) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90148159221235650873622790144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (60644235143 : Int) * 90148159221235650873622790144000 ≤ (4972176762373865342274752792821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66471661770910968086140966404096 rfl
  have hInt80 : (4972176762373865342274752792821 : Int) * 1099511627776 < ((60644235143 : Int)+1) * 90148159221235650873622790144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23676497450324682787481823739903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.lo))) = N3.frac (60644235143) 1099511627776 := root129_rdn_cert (60644235143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180296318442471301747245580288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((60644235148 : Int)-1) * 180296318442471301747245580288000 < (9944353525394841004685116317723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123263371214890554277574945538047 rfl
  have hInt84 : (9944353525394841004685116317723 : Int) * 1099511627776 ≤ (60644235148 : Int) * 180296318442471301747245580288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57032947227580747469670634749952 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.hi))) = N3.frac (60644235148) 1099511627776 := root129_rup_cert (60644235148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P06.g.lo = N3.frac (60644235143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (60644235143 : Int) * 1099511627776 = (60644235143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.lo))) = q11EdgeS004G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P06.g.hi = N3.frac (15161058787) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60644235148 : Int) * 274877906944 = (15161058787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P06AtanValue.hi))) = q11EdgeS004G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P06.l.lo = N3.frac (254294515481) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (254294515481 : Int) * 1099511627776 = (254294515481 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.lo) = q11EdgeS004G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P06.l.hi = N3.frac (508589030967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (508589030967 : Int) * 2199023255552 = (508589030967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P06LogValue.hi) = q11EdgeS004G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P06.a.lo = N3.frac (754722493693) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (754722493693 : Int) * 1099511627776 = (754722493693 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082P06AtanValue.lo = q11EdgeS004G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P06.a.hi = N3.frac (754722493695) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (754722493695 : Int) * 1099511627776 = (754722493695 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082P06AtanValue.hi = q11EdgeS004G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P06_exact : edge (q11EdgeS004G033082X - pinnedEdge 6) q11EdgeS004G033082Y = q11EdgeS004G033082P06 := by
  rw [q11EdgeS004G033082P06U_exact]
  exact q11EdgeS004G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
