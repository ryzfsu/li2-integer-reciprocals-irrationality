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
def q11EdgeS004G033082P04U : Rat := ((429903781388480943331 : Rat) / 409946365931480845000)
def q11EdgeS004G033082P04LogArgument : Rat := ((344510538621264407439960962353343633375561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082P04AtanArgument : Rat := ((429903781388480943331 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082P04U_exact : q11EdgeS004G033082X - pinnedEdge 4 = q11EdgeS004G033082P04U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (24 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (429903781388480943331 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 4) = N3.frac (429903781388480943331) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P04U = N3.frac (429903781388480943331) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (429903781388480943331 : Int) * 409946365931480845000 = (429903781388480943331 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 4) = q11EdgeS004G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P04LogArgument_exact : q11EdgeS004G033082P04U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P04LogArgument := by
  have hBridge1 : q11EdgeS004G033082P04U = N3.frac (429903781388480943331) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (429903781388480943331 : Int) * (429903781388480943331 : Int) * (168056022940427598817413414601914025000000 : Int) = (184817261252114813919804712353343633375561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082P04U * q11EdgeS004G033082P04U) = N3.frac (184817261252114813919804712353343633375561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04U ^ 2) = (q11EdgeS004G033082P04U * q11EdgeS004G033082P04U) := pow_two q11EdgeS004G033082P04U
  have hBridge8 : (q11EdgeS004G033082P04U ^ 2) = N3.frac (184817261252114813919804712353343633375561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((184817261252114813919804712353343633375561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P04U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P04LogArgument = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 = (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P04U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P04AtanArgument_exact : q11EdgeS004G033082P04U / q11EdgeS004G033082Y = q11EdgeS004G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P04U = N3.frac (429903781388480943331) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (429903781388480943331 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (429903781388480943331 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P04U / q11EdgeS004G033082Y) = N3.frac (429903781388480943331) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P04AtanArgument = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (429903781388480943331 : Int) * 399616412787500000000 = (429903781388480943331 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P04U / q11EdgeS004G033082Y) = q11EdgeS004G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P04LogK : Int := 1
def q11EdgeS004G033082P04LogDown : Rat := ((1126985324529 : Rat) / 1099511627776)
def q11EdgeS004G033082P04LogUp : Rat := ((563492662265 : Rat) / 549755813888)
def q11EdgeS004G033082P04LogY : Rat := ((27473696753 : Rat) / 2226496952305)
theorem q11EdgeS004G033082P04LogK_exact : logRed q11EdgeS004G033082P04LogArgument = q11EdgeS004G033082P04LogK := by
  have hBridge1 : q11EdgeS004G033082P04LogArgument = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (63112989368839827606751036081510109682041 : Int) * 344510538621264407439960962353343633375561 + (-129380010195556164380985605682232101449490 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P04LogArgument.num = (344510538621264407439960962353343633375561 : Int) ∧ q11EdgeS004G033082P04LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (63112989368839827606751036081510109682041) (-129380010195556164380985605682232101449490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 344510538621264407439960962353343633375561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (344510538621264407439960962353343633375561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 344510538621264407439960962353343633375561 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (344510538621264407439960962353343633375561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P04LogArgument / pow2z (1 : Int)) = N3.frac (344510538621264407439960962353343633375561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (344510538621264407439960962353343633375561 : Int) * 3 ≤ (4 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310916567659627568219424429755281299873317 rfl
  have hBridge42 : (q11EdgeS004G033082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (336112045880855197634826829203828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336112045880855197634826829203828049999999 rfl
  have hInt45 : (2 : Int) * 336112045880855197634826829203828050000000 ≤ (344510538621264407439960962353343633375561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361307524102082827050229228652374800126683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 344510538621264407439960962353343633375561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G033082P04LogDown_exact : rdn (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK) = q11EdgeS004G033082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogArgument = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344510538621264407439960962353343633375561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK) = N3.frac (344510538621264407439960962353343633375561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126985324529 : Int) * 336112045880855197634826829203828050000000 ≤ (344510538621264407439960962353343633375561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311210817061815364028104390685998197182336 rfl
  have hInt18 : (344510538621264407439960962353343633375561 : Int) * 1099511627776 < ((1126985324529 : Int)+1) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24901228819039833606722438517829852817663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK)) = N3.frac (1126985324529) 1099511627776 := root129_rdn_cert (1126985324529 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P04LogDown = N3.frac (1126985324529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126985324529 : Int) * 1099511627776 = (1126985324529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK)) = q11EdgeS004G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P04LogUp_exact : rup (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK) = q11EdgeS004G033082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogArgument = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (336112045880855197634826829203828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344510538621264407439960962353343633375561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (344510538621264407439960962353343633375561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK) = N3.frac (344510538621264407439960962353343633375561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (336112045880855197634826829203828050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126985324530 : Int)-1) * 336112045880855197634826829203828050000000 < (344510538621264407439960962353343633375561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311210817061815364028104390685998197182335 rfl
  have hInt18 : (344510538621264407439960962353343633375561 : Int) * 1099511627776 ≤ (1126985324530 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24901228819039833606722438517829852817664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK)) = N3.frac (1126985324530) 1099511627776 := root129_rup_cert (1126985324530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P04LogUp = N3.frac (563492662265) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126985324530 : Int) * 549755813888 = (563492662265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P04LogArgument / pow2z q11EdgeS004G033082P04LogK)) = q11EdgeS004G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P04LogY_exact : logCoordinate q11EdgeS004G033082P04LogDown = q11EdgeS004G033082P04LogY := by
  have hBridge1 : q11EdgeS004G033082P04LogDown = N3.frac (1126985324529) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1126985324529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (27473696753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P04LogDown - (1 : Rat)) = N3.frac (27473696753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1126985324529 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2226496952305 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P04LogDown + (1 : Rat)) = N3.frac (2226496952305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27473696753 : Int) * 1099511627776 * (2226496952305 : Int) = (27473696753 : Int) * 1099511627776 * (2226496952305 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P04LogDown - (1 : Rat)) / (q11EdgeS004G033082P04LogDown + (1 : Rat))) = N3.frac (27473696753) (2226496952305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P04LogDown = ((q11EdgeS004G033082P04LogDown - (1 : Rat)) / (q11EdgeS004G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P04LogDown = N3.frac (27473696753) (2226496952305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt23 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27473696753 : Int) * 2226496952305 = (27473696753 : Int) * 2226496952305 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P04LogDown = q11EdgeS004G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P04LogH0 : Rat := ((2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012 : Rat) / 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125)
def q11EdgeS004G033082P04LogH1 : Rat := ((139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543 : Rat) / 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125)
def q11EdgeS004G033082P04LogH2 : Rat := ((16886634222783174062799813366737380891986786595948004612748274905931291792352 : Rat) / 84423988226612789083151135145126678207648820799988313221482633890438677703125)
def q11EdgeS004G033082P04LogH3 : Rat := ((2433184546337550006453572147938023226188975231680303 : Rat) / 17030274752943327707960510509080811433229106287883125)
def q11EdgeS004G033082P04LogH4 : Rat := ((54536968700977470117630356 : Rat) / 490771579183721891036489475)
def q11EdgeS004G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P04LogP1 : Rat := ((754804013275802743009 : Rat) / 4957288678623453444813025)
def q11EdgeS004G033082P04LogP2 : Rat := ((569729098457258203515268943285288498374081 : Rat) / 24574711043208265090852107516711127609277209650625)
def q11EdgeS004G033082P04LogP3 : Rat := ((430033809995543449117052147840883903207931733874543176389549729 : Rat) / 121823936834939089586076674091091887745524993939377075355674796378699390625)
def q11EdgeS004G033082P04LogP4 : Rat := ((324591245628920211892794273252692257099061223538415254768815398237304017380612594561 : Rat) / 603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625)
def q11EdgeS004G033082P04LogP5 : Rat := ((245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049 : Rat) / 2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625)
def q11EdgeS004G033082P04LogP6 : Rat := ((184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441 : Rat) / 14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625)
theorem q11EdgeS004G033082P04LogH6_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 6 0 = q11EdgeS004G033082P04LogH6 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P04LogH5_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 5 1 = q11EdgeS004G033082P04LogH5 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4957288678623453444813025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH6)) = q11EdgeS004G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 5 0 q11EdgeS004G033082P04LogH6 q11EdgeS004G033082P04LogH5 q11EdgeS004G033082P04LogH6_exact hBridge32
theorem q11EdgeS004G033082P04LogH4_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 4 2 = q11EdgeS004G033082P04LogH4 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH4 = N3.frac (54536968700977470117630356) (490771579183721891036489475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54530175464857987892943275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (1 : Int) * (54530175464857987892943275 : Int) = (754804013275802743009 : Int) * 4957288678623453444813025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH5) = N3.frac (754804013275802743009) (54530175464857987892943275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54530175464857987892943275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490771579183721891036489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54530175464857987892943275 + (754804013275802743009 : Int) * 9) * (490771579183721891036489475 : Int) = (54536968700977470117630356 : Int) * 9 * 54530175464857987892943275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH5)) = N3.frac (54536968700977470117630356) (490771579183721891036489475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490771579183721891036489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490771579183721891036489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54536968700977470117630356 : Int) * 490771579183721891036489475 = (54536968700977470117630356 : Int) * 490771579183721891036489475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH5)) = q11EdgeS004G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 4 1 q11EdgeS004G033082P04LogH5 q11EdgeS004G033082P04LogH4 q11EdgeS004G033082P04LogH5_exact hBridge32
theorem q11EdgeS004G033082P04LogH3_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 3 3 = q11EdgeS004G033082P04LogH3 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH3 = N3.frac (2433184546337550006453572147938023226188975231680303) (17030274752943327707960510509080811433229106287883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH4 = N3.frac (54536968700977470117630356) (490771579183721891036489475) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490771579183721891036489475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2432896393277618243994358644154401633318443755411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (54536968700977470117630356 : Int) * (2432896393277618243994358644154401633318443755411875 : Int) = (41164722847394637030500540517370410075925181204 : Int) * 4957288678623453444813025 * 490771579183721891036489475 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH4) = N3.frac (41164722847394637030500540517370410075925181204) (2432896393277618243994358644154401633318443755411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2432896393277618243994358644154401633318443755411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17030274752943327707960510509080811433229106287883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2432896393277618243994358644154401633318443755411875 + (41164722847394637030500540517370410075925181204 : Int) * 7) * (17030274752943327707960510509080811433229106287883125 : Int) = (2433184546337550006453572147938023226188975231680303 : Int) * 7 * 2432896393277618243994358644154401633318443755411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH4)) = N3.frac (2433184546337550006453572147938023226188975231680303) (17030274752943327707960510509080811433229106287883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17030274752943327707960510509080811433229106287883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17030274752943327707960510509080811433229106287883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2433184546337550006453572147938023226188975231680303 : Int) * 17030274752943327707960510509080811433229106287883125 = (2433184546337550006453572147938023226188975231680303 : Int) * 17030274752943327707960510509080811433229106287883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH4)) = q11EdgeS004G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 3 2 q11EdgeS004G033082P04LogH4 q11EdgeS004G033082P04LogH3 q11EdgeS004G033082P04LogH4_exact hBridge32
theorem q11EdgeS004G033082P04LogH2_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 2 4 = q11EdgeS004G033082P04LogH2 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH2 = N3.frac (16886634222783174062799813366737380891986786595948004612748274905931291792352) (84423988226612789083151135145126678207648820799988313221482633890438677703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH3 = N3.frac (2433184546337550006453572147938023226188975231680303) (17030274752943327707960510509080811433229106287883125) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17030274752943327707960510509080811433229106287883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (2433184546337550006453572147938023226188975231680303 : Int) * (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) = (1836577460616246169586337712045250457022435950341968451748127843556251727 : Int) * 4957288678623453444813025 * 17030274752943327707960510509080811433229106287883125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH3) = N3.frac (1836577460616246169586337712045250457022435950341968451748127843556251727) (84423988226612789083151135145126678207648820799988313221482633890438677703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84423988226612789083151135145126678207648820799988313221482633890438677703125 + (1836577460616246169586337712045250457022435950341968451748127843556251727 : Int) * 5) * (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) = (16886634222783174062799813366737380891986786595948004612748274905931291792352 : Int) * 5 * 84423988226612789083151135145126678207648820799988313221482633890438677703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH3)) = N3.frac (16886634222783174062799813366737380891986786595948004612748274905931291792352) (84423988226612789083151135145126678207648820799988313221482633890438677703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16886634222783174062799813366737380891986786595948004612748274905931291792352 : Int) * 84423988226612789083151135145126678207648820799988313221482633890438677703125 = (16886634222783174062799813366737380891986786595948004612748274905931291792352 : Int) * 84423988226612789083151135145126678207648820799988313221482633890438677703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH3)) = q11EdgeS004G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 2 3 q11EdgeS004G033082P04LogH3 q11EdgeS004G033082P04LogH2 q11EdgeS004G033082P04LogH3_exact hBridge32
theorem q11EdgeS004G033082P04LogH1_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 1 5 = q11EdgeS004G033082P04LogH1 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH1 = N3.frac (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543) (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH2 = N3.frac (16886634222783174062799813366737380891986786595948004612748274905931291792352) (84423988226612789083151135145126678207648820799988313221482633890438677703125) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84423988226612789083151135145126678207648820799988313221482633890438677703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (16886634222783174062799813366737380891986786595948004612748274905931291792352 : Int) * (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) = (12746099282077255850312065353636107167380578996542542311990882294760295576229904028593449647667168 : Int) * 4957288678623453444813025 * 84423988226612789083151135145126678207648820799988313221482633890438677703125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH2) = N3.frac (12746099282077255850312065353636107167380578996542542311990882294760295576229904028593449647667168) (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 + (12746099282077255850312065353636107167380578996542542311990882294760295576229904028593449647667168 : Int) * 3) * (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) = (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543 : Int) * 3 * 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH2)) = N3.frac (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543) (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543 : Int) * 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 = (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543 : Int) * 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH2)) = q11EdgeS004G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 1 4 q11EdgeS004G033082P04LogH2 q11EdgeS004G033082P04LogH1 q11EdgeS004G033082P04LogH2_exact hBridge32
theorem q11EdgeS004G033082P04LogH0_exact : hsum (q11EdgeS004G033082P04LogY ^ 2) 0 6 = q11EdgeS004G033082P04LogH0 := by
  have hBridge1 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt2 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge6 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge8 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P04LogH0 = N3.frac (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012) (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P04LogH1 = N3.frac (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543) (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125) := rfl
  have hInt19 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (754804013275802743009 : Int) * (139517439779291178554731355950041105833032197695009205770724923858056537186600776044809659033675401543 : Int) * (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) = (105308323467374108457332246207133758403853700933456248671785036588252962599784655507405104173546497082828484107488911062887 : Int) * 4957288678623453444813025 * 418514081040027303896643131654062409177594451348037989685238798927285330673073638422343196752083203125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH1) = N3.frac (105308323467374108457332246207133758403853700933456248671785036588252962599784655507405104173546497082828484107488911062887) (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 + (105308323467374108457332246207133758403853700933456248671785036588252962599784655507405104173546497082828484107488911062887 : Int) * 1) * (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) = (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012 : Int) * 1 * 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH1)) = N3.frac (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012) (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012 : Int) * 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 = (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012 : Int) * 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P04LogY ^ 2) * q11EdgeS004G033082P04LogH1)) = q11EdgeS004G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 0 5 q11EdgeS004G033082P04LogH1 q11EdgeS004G033082P04LogH0 q11EdgeS004G033082P04LogH1_exact hBridge32
theorem q11EdgeS004G033082P04LogP0_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P04LogP0 := by
  have hBridge1 : q11EdgeS004G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P04LogP1_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P04LogP1 := by
  have hBridge1 : q11EdgeS004G033082P04LogP1 = N3.frac (754804013275802743009) (4957288678623453444813025) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (754804013275802743009 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 1 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP0 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (754804013275802743009 : Int) * 4957288678623453444813025 = (754804013275802743009 : Int) * 4957288678623453444813025 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP0 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 0 q11EdgeS004G033082P04LogP0 q11EdgeS004G033082P04LogP1 q11EdgeS004G033082P04LogP0_exact hBridge19
theorem q11EdgeS004G033082P04LogP2_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P04LogP2 := by
  have hBridge1 : q11EdgeS004G033082P04LogP2 = N3.frac (569729098457258203515268943285288498374081) (24574711043208265090852107516711127609277209650625) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP1 = N3.frac (754804013275802743009) (4957288678623453444813025) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24574711043208265090852107516711127609277209650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (754804013275802743009 : Int) * (754804013275802743009 : Int) * (24574711043208265090852107516711127609277209650625 : Int) = (569729098457258203515268943285288498374081 : Int) * 4957288678623453444813025 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP1 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (569729098457258203515268943285288498374081) (24574711043208265090852107516711127609277209650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24574711043208265090852107516711127609277209650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24574711043208265090852107516711127609277209650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (569729098457258203515268943285288498374081 : Int) * 24574711043208265090852107516711127609277209650625 = (569729098457258203515268943285288498374081 : Int) * 24574711043208265090852107516711127609277209650625 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP1 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 1 q11EdgeS004G033082P04LogP1 q11EdgeS004G033082P04LogP2 q11EdgeS004G033082P04LogP1_exact hBridge19
theorem q11EdgeS004G033082P04LogP3_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P04LogP3 := by
  have hBridge1 : q11EdgeS004G033082P04LogP3 = N3.frac (430033809995543449117052147840883903207931733874543176389549729) (121823936834939089586076674091091887745524993939377075355674796378699390625) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP2 = N3.frac (569729098457258203515268943285288498374081) (24574711043208265090852107516711127609277209650625) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (24574711043208265090852107516711127609277209650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121823936834939089586076674091091887745524993939377075355674796378699390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569729098457258203515268943285288498374081 : Int) * (754804013275802743009 : Int) * (121823936834939089586076674091091887745524993939377075355674796378699390625 : Int) = (430033809995543449117052147840883903207931733874543176389549729 : Int) * 24574711043208265090852107516711127609277209650625 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP2 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (430033809995543449117052147840883903207931733874543176389549729) (121823936834939089586076674091091887745524993939377075355674796378699390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121823936834939089586076674091091887745524993939377075355674796378699390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121823936834939089586076674091091887745524993939377075355674796378699390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430033809995543449117052147840883903207931733874543176389549729 : Int) * 121823936834939089586076674091091887745524993939377075355674796378699390625 = (430033809995543449117052147840883903207931733874543176389549729 : Int) * 121823936834939089586076674091091887745524993939377075355674796378699390625 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP2 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 2 q11EdgeS004G033082P04LogP2 q11EdgeS004G033082P04LogP3 q11EdgeS004G033082P04LogP2_exact hBridge19
theorem q11EdgeS004G033082P04LogP4_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P04LogP4 := by
  have hBridge1 : q11EdgeS004G033082P04LogP4 = N3.frac (324591245628920211892794273252692257099061223538415254768815398237304017380612594561) (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP3 = N3.frac (430033809995543449117052147840883903207931733874543176389549729) (121823936834939089586076674091091887745524993939377075355674796378699390625) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (121823936834939089586076674091091887745524993939377075355674796378699390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430033809995543449117052147840883903207931733874543176389549729 : Int) * (754804013275802743009 : Int) * (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 : Int) = (324591245628920211892794273252692257099061223538415254768815398237304017380612594561 : Int) * 121823936834939089586076674091091887745524993939377075355674796378699390625 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP3 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (324591245628920211892794273252692257099061223538415254768815398237304017380612594561) (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324591245628920211892794273252692257099061223538415254768815398237304017380612594561 : Int) * 603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 = (324591245628920211892794273252692257099061223538415254768815398237304017380612594561 : Int) * 603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP3 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 3 q11EdgeS004G033082P04LogP3 q11EdgeS004G033082P04LogP4 q11EdgeS004G033082P04LogP3_exact hBridge19
theorem q11EdgeS004G033082P04LogP5_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P04LogP5 := by
  have hBridge1 : q11EdgeS004G033082P04LogP5 = N3.frac (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049) (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP4 = N3.frac (324591245628920211892794273252692257099061223538415254768815398237304017380612594561) (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324591245628920211892794273252692257099061223538415254768815398237304017380612594561 : Int) * (754804013275802743009 : Int) * (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 : Int) = (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049 : Int) * 603916422857182256705112744089556145999414792710011529127328714180786912948158208401649634562890625 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP4 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049) (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049 : Int) * 2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 = (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049 : Int) * 2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP4 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 4 q11EdgeS004G033082P04LogP4 q11EdgeS004G033082P04LogP5 q11EdgeS004G033082P04LogP4_exact hBridge19
theorem q11EdgeS004G033082P04LogP6_exact : (q11EdgeS004G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P04LogP6 := by
  have hBridge1 : q11EdgeS004G033082P04LogP6 = N3.frac (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441) (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625) := rfl
  have hBridge2 : q11EdgeS004G033082P04LogP5 = N3.frac (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049) (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625) := rfl
  have hBridge3 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hInt4 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge8 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge10 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge9.trans hBridge8
  have hInt11 : (2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245002774874900840694655719013384843117218355161542432450641893995839053607313286275613138049696194174049 : Int) * (754804013275802743009 : Int) * (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 : Int) = (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441 : Int) * 2993788045864683786356214738760623337576812658945170450693150848149909533533325954816753918326009701600170538892056650390625 * 4957288678623453444813025 := rfl
  have hBridge15 : (q11EdgeS004G033082P04LogP5 * (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441) (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441 : Int) * 14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 = (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441 : Int) * 14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 := rfl
  have hBridge19 : (q11EdgeS004G033082P04LogP5 * (q11EdgeS004G033082P04LogY ^ 2)) = q11EdgeS004G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04LogY ^ 2) 5 q11EdgeS004G033082P04LogP5 q11EdgeS004G033082P04LogP6 q11EdgeS004G033082P04LogP5_exact hBridge19
def q11EdgeS004G033082P04LogPositive : QI := ⟨((98657431147 : Rat) / 137438953472), ((394629724589 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082P04LogPositive_exact : logPos q11EdgeS004G033082P04LogArgument q11EdgeS004G033082P04LogK = q11EdgeS004G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P04LogArgument q11EdgeS004G033082P04LogK q11EdgeS004G033082P04LogDown q11EdgeS004G033082P04LogUp q11EdgeS004G033082P04LogY q11EdgeS004G033082P04LogH0 q11EdgeS004G033082P04LogP6 q11EdgeS004G033082P04LogPositive
    q11EdgeS004G033082P04LogDown_exact q11EdgeS004G033082P04LogUp_exact q11EdgeS004G033082P04LogY_exact q11EdgeS004G033082P04LogH0_exact q11EdgeS004G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04LogDown = N3.frac (1126985324529) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P04LogUp = N3.frac (563492662265) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082P04LogY = N3.frac (27473696753) (2226496952305) := rfl
  have hBridge7 : q11EdgeS004G033082P04LogH0 = N3.frac (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012) (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125) := rfl
  have hBridge8 : q11EdgeS004G033082P04LogP6 = N3.frac (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441) (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1126985324529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126985324528 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2226496952305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226496952304 rfl
  have hInt15 : (0 : Int) * 2226496952305 ≤ (27473696753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27473696753 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27473696753 : Int) * (2074800424107693238053314146207319106699135026349936578579025322804475559701194671343517870504098269706001011936302747631766012 : Int) * (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) = (57002437674930554636625392899544990206554886521338822020662497365038097038430569692311309066465919105614678266249115040435828323540159036 : Int) * 2226496952305 * 2074695115784225863944856813961111972940731172649003122330353537767887306738594886688010465399924723208918183452195258720703125 := rfl
  have hBridge21 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0) = N3.frac (57002437674930554636625392899544990206554886521338822020662497365038097038430569692311309066465919105614678266249115040435828323540159036) (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (57002437674930554636625392899544990206554886521338822020662497365038097038430569692311309066465919105614678266249115040435828323540159036 : Int) * (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) = (114004875349861109273250785799089980413109773042677644041324994730076194076861139384622618132931838211229356532498230080871656647080318072 : Int) * 1 * 4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) = N3.frac (114004875349861109273250785799089980413109773042677644041324994730076194076861139384622618132931838211229356532498230080871656647080318072) (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33043600655087462463246798468969118929276689184494843190751067612166802099033499685679432112323602022388628372045774900747225356767454844918335061861304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27473696753 : Int) * (184929077739283164888714003055169460609032538790665447755082502191213051331745613246434221333057857850823804570947599363973441 : Int) * (33043600655087462463246798468969118929276689184494843190751067612166802099033499685679432112323602022388628372045774900747225356767454844918335061861304931640625 : Int) = (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 2226496952305 * 14841071585963229124388225789958642648678237748895863153796865988370218066474399186783499517835690560356420713005793768219116905155603459746337890625 := rfl
  have hBridge31 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) = N3.frac (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073) (33043600655087462463246798468969118929276689184494843190751067612166802099033499685679432112323602022388628372045774900747225356767454844918335061861304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2226496952305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27473696753 : Int) * (27473696753 : Int) * (4957288678623453444813025 : Int) = (754804013275802743009 : Int) * 2226496952305 * 2226496952305 := rfl
  have hBridge36 : (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) = N3.frac (754804013275802743009) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082P04LogY ^ 2) = (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogY) := pow_two q11EdgeS004G033082P04LogY
  have hBridge38 : (q11EdgeS004G033082P04LogY ^ 2) = N3.frac (754804013275802743009) (4957288678623453444813025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4957288678623453444813025 - (754804013275802743009 : Int) * 1) * (4957288678623453444813025 : Int) = (4956533874610177642070016 : Int) * 1 * 4957288678623453444813025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2)) = N3.frac (4956533874610177642070016) (4957288678623453444813025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33043600655087462463246798468969118929276689184494843190751067612166802099033499685679432112323602022388628372045774900747225356767454844918335061861304931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4957288678623453444813025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33038569388198549160272283667062980369278437522064388716962196319542571649627229950873537358742983524162930412284471241074999231669268403503750132531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4956533874610177642070016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 4957288678623453444813025 * (33038569388198549160272283667062980369278437522064388716962196319542571649627229950873537358742983524162930412284471241074999231669268403503750132531200000000000 : Int) = (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 33043600655087462463246798468969118929276689184494843190751067612166802099033499685679432112323602022388628372045774900747225356767454844918335061861304931640625 * (4956533874610177642070016 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))) = N3.frac (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073) (33038569388198549160272283667062980369278437522064388716962196319542571649627229950873537358742983524162930412284471241074999231669268403503750132531200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33038569388198549160272283667062980369278437522064388716962196319542571649627229950873537358742983524162930412284471241074999231669268403503750132531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * (16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 : Int) = (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 1 * 33038569388198549160272283667062980369278437522064388716962196319542571649627229950873537358742983524162930412284471241074999231669268403503750132531200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2)))) = N3.frac (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073) (16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G033082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G033082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((563492662265 : Int) * 1099511627776 - (1126985324529 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126985324529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1126985324529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1126985324529 : Int) = (1 : Int) * 1099511627776 * (1126985324529 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) / q11EdgeS004G033082P04LogDown) = N3.frac (1) (1126985324529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((114004875349861109273250785799089980413109773042677644041324994730076194076861139384622618132931838211229356532498230080871656647080318072 : Int) * 16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 - (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125) * (3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000 : Int) = (94178171090382902555590057019448664521088423068721772560109072448818960382990328466486395310725960655125111577805494246644920261352337075213691269130857730224329 : Int) * 4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 * 16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) = N3.frac (94178171090382902555590057019448664521088423068721772560109072448818960382990328466486395310725960655125111577805494246644920261352337075213691269130857730224329) (3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((94178171090382902555590057019448664521088423068721772560109072448818960382990328466486395310725960655125111577805494246644920261352337075213691269130857730224329 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000) * (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Int) = (26749965401707208555861305863566217096897761464708810918189597606918927749092323975737761094604701914787487449312016689534325937446958177826054787428360697575358056957313 : Int) * 3815954764336932428011448763545774232651659533798436896809133674907167025531945059325893564934814597040818462618856428344162411257800500604683140307353600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogK : Rat) * L2.lo)) = N3.frac (26749965401707208555861305863566217096897761464708810918189597606918927749092323975737761094604701914787487449312016689534325937446958177826054787428360697575358056957313) (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((114004875349861109273250785799089980413109773042677644041324994730076194076861139384622618132931838211229356532498230080871656647080318072 : Int) * 16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 + (5080685402621028467750625512082441289799138663444451858698101279697845393504201780470553655466115000797313518015949618779141991179937073 : Int) * 4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125) * (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) = (18835634218076580511118480859220935087248104771541670929596991930176294343949809397855523143059551919269537794718863918355057724039532088787513446546156572230411 : Int) * 4619302352255647986066979280864028182541383584301314225364961241233375800952176204528912116596877049201077035252409627203416481019189453125 * 16519284694099274580136141833531490184639218761032194358481098159771285824813614975436768679371491762081465206142235620537499615834634201751875066265600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) = N3.frac (18835634218076580511118480859220935087248104771541670929596991930176294343949809397855523143059551919269537794718863918355057724039532088787513446546156572230411) (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126985324529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((18835634218076580511118480859220935087248104771541670929596991930176294343949809397855523143059551919269537794718863918355057724039532088787513446546156572230411 : Int) * 1126985324529 + (1 : Int) * 763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000) * (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) = (18835634218753777397587562627547623161550247906836393000164771039987906749552963856096117146975706274546055366714225498536757596603900326882696753625836572230411 : Int) * 763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 * 1126985324529 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) / q11EdgeS004G033082P04LogDown)) = N3.frac (18835634218753777397587562627547623161550247906836393000164771039987906749552963856096117146975706274546055366714225498536757596603900326882696753625836572230411) (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18835634218753777397587562627547623161550247906836393000164771039987906749552963856096117146975706274546055366714225498536757596603900326882696753625836572230411 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000) * (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Int) = (26749965401740274810120717102654365375361377336085822311484191769857589958678101558637188413449277264171579820607919500501900997840376351532538722098830674445791739968127 : Int) * 763190952867386485602289752709154846530331906759687379361826734981433405106389011865178712986962919408163692523771285668832482251560100120936628061470720000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) / q11EdgeS004G033082P04LogDown)) + ((q11EdgeS004G033082P04LogK : Rat) * L2.hi)) = N3.frac (26749965401740274810120717102654365375361377336085822311484191769857589958678101558637188413449277264171579820607919500501900997840376351532538722098830674445791739968127) (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (789259449176 : Int) * 37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 ≤ (26749965401707208555861305863566217096897761464708810918189597606918927749092323975737761094604701914787487449312016689534325937446958177826054787428360697575358056957313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14218192535441095333680909085326039552753207760276137018168165231016470802117114700584595250231134233177216061341917092683502646581401073227171439080793631171738377125888 rfl
  have hInt114 : (26749965401707208555861305863566217096897761464708810918189597606918927749092323975737761094604701914787487449312016689534325937446958177826054787428360697575358056957313 : Int) * 1099511627776 < ((789259449176 : Int)+1) * 37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23046990710036760408618395246175661937985654874474223302233530812998832181593286269394834094835414566049526737670352715364958400858056940490437352983206368828261622874111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogK : Rat) * L2.lo))) = N3.frac (789259449176) 1099511627776 := root129_rdn_cert (789259449176 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((789259449178 : Int)-1) * 37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 < (26749965401740274810120717102654365375361377336085822311484191769857589958678101558637188413449277264171579820607919500501900997840376351532538722098830674445791739968127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13309740335183584448580636357006749190540788752962736291763126892476348690846826771607567853951907637852351508782127493263764727819217314631249074764402685450636127895551 rfl
  have hInt118 : (26749965401740274810120717102654365375361377336085822311484191769857589958678101558637188413449277264171579820607919500501900997840376351532538722098830674445791739968127 : Int) * 1099511627776 ≤ (789259449178 : Int) * 37265183245477855742299304331501701490738862634750360320401696044015302983710400969979429345066548799226742799012269808048461047439458013717608792064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23955442910294271293718667974494952300198073881787624028638569151538954292863574198371861491114641161374391290230142314784696319620240699086359717299597314549363872104448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) / q11EdgeS004G033082P04LogDown)) + ((q11EdgeS004G033082P04LogK : Rat) * L2.hi))) = N3.frac (789259449178) 1099511627776 := root129_rup_cert (789259449178 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082P04LogPositive.lo = N3.frac (98657431147) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G033082P04LogPositive.hi = N3.frac (394629724589) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (789259449176 : Int) * 137438953472 = (98657431147 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogK : Rat) * L2.lo))) = q11EdgeS004G033082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (789259449178 : Int) * 549755813888 = (394629724589 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P04LogY * q11EdgeS004G033082P04LogP6) / ((1 : Rat) - (q11EdgeS004G033082P04LogY ^ 2))))) + ((q11EdgeS004G033082P04LogUp - q11EdgeS004G033082P04LogDown) / q11EdgeS004G033082P04LogDown)) + ((q11EdgeS004G033082P04LogK : Rat) * L2.hi))) = q11EdgeS004G033082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082P04LogValue : QI := ⟨((98657431147 : Rat) / 137438953472), ((394629724589 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082P04LogValue_exact : logI q11EdgeS004G033082P04LogArgument = q11EdgeS004G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P04LogArgument q11EdgeS004G033082P04LogK q11EdgeS004G033082P04LogPositive q11EdgeS004G033082P04LogValue q11EdgeS004G033082P04LogK_exact q11EdgeS004G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04LogArgument = N3.frac (344510538621264407439960962353343633375561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (344510538621264407439960962353343633375561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344510538621264407439960962353343633375560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P04LogPositive.lo = N3.frac (98657431147) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G033082P04LogPositive.hi = N3.frac (394629724589) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G033082P04LogValue.lo = N3.frac (98657431147) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G033082P04LogValue.hi = N3.frac (394629724589) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (98657431147 : Int) * 137438953472 = (98657431147 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G033082P04LogPositive.lo = q11EdgeS004G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394629724589 : Int) * 549755813888 = (394629724589 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G033082P04LogPositive.hi = q11EdgeS004G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P04AtanMagnitude : Rat := ((429903781388480943331 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P04AtanReduced : Rat := ((399616412787500000000 : Rat) / 429903781388480943331)
def q11EdgeS004G033082P04AtanRatio : Rat := ((308754306984557170007 : Rat) / 2918464363916423773324)
def q11EdgeS004G033082P04AtanDown : Rat := ((58160544095 : Rat) / 549755813888)
def q11EdgeS004G033082P04AtanUp : Rat := ((116321088191 : Rat) / 1099511627776)
def q11EdgeS004G033082P04AtanIndex : Nat := 3
theorem q11EdgeS004G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P04AtanArgument = q11EdgeS004G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P04AtanArgument = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (429903781388480943331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429903781388480943331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P04AtanMagnitude = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (429903781388480943331 : Int) * 399616412787500000000 = (429903781388480943331 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P04AtanArgument = q11EdgeS004G033082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P04AtanMagnitude = q11EdgeS004G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P04AtanMagnitude = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (429903781388480943331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30287368600980943330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (429903781388480943331 : Int) = (399616412787500000000 : Int) * 1 * (429903781388480943331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082P04AtanMagnitude) = N3.frac (399616412787500000000) (429903781388480943331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082P04AtanReduced = N3.frac (399616412787500000000) (429903781388480943331) := rfl
  have hInt14 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 429903781388480943331 = (399616412787500000000 : Int) * 429903781388480943331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082P04AtanMagnitude) = q11EdgeS004G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082P04AtanIndex_exact : atIdx q11EdgeS004G033082P04AtanReduced = q11EdgeS004G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P04AtanReduced = N3.frac (399616412787500000000) (429903781388480943331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (429903781388480943331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429903781388480943330 rfl
  have hInt12 : (1 : Int) * 429903781388480943331 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2767027520911519056669 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (429903781388480943331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429903781388480943330 rfl
  have hInt24 : (3 : Int) * 429903781388480943331 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1907219958134557170007 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (429903781388480943331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429903781388480943330 rfl
  have hInt36 : (5 : Int) * 429903781388480943331 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1047412395357595283345 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P04AtanIndex]
theorem q11EdgeS004G033082P04AtanRatio_exact : (q11EdgeS004G033082P04AtanReduced - (q11EdgeS004G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P04AtanReduced * ((q11EdgeS004G033082P04AtanIndex : Rat) / 4)) = q11EdgeS004G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P04AtanReduced = N3.frac (399616412787500000000) (429903781388480943331) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1719615125553923773324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (3 : Int) * 429903781388480943331) * (1719615125553923773324 : Int) = (308754306984557170007 : Int) * 429903781388480943331 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P04AtanReduced - ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (308754306984557170007) (1719615125553923773324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (3 : Int) * (429903781388480943331 : Int) = (299712309590625000000 : Int) * 429903781388480943331 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P04AtanReduced * ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (299712309590625000000) (429903781388480943331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 429903781388480943331 + (299712309590625000000 : Int) * 1) * (429903781388480943331 : Int) = (729616090979105943331 : Int) * 1 * 429903781388480943331 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P04AtanReduced * ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (729616090979105943331) (429903781388480943331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1719615125553923773324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (429903781388480943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2918464363916423773324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (729616090979105943331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (308754306984557170007 : Int) * 429903781388480943331 * (2918464363916423773324 : Int) = (308754306984557170007 : Int) * 1719615125553923773324 * (729616090979105943331 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P04AtanReduced - ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P04AtanReduced * ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (308754306984557170007) (2918464363916423773324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P04AtanRatio = N3.frac (308754306984557170007) (2918464363916423773324) := rfl
  have hInt35 : (2918464363916423773324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2918464363916423773324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (308754306984557170007 : Int) * 2918464363916423773324 = (308754306984557170007 : Int) * 2918464363916423773324 := rfl
  have hBridge38 : ((q11EdgeS004G033082P04AtanReduced - ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P04AtanReduced * ((q11EdgeS004G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P04AtanDown_exact : rdn q11EdgeS004G033082P04AtanRatio = q11EdgeS004G033082P04AtanDown := by
  have hBridge1 : q11EdgeS004G033082P04AtanRatio = N3.frac (308754306984557170007) (2918464363916423773324) := rfl
  have hInt2 : 0 < (2918464363916423773324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116321088190 : Int) * 2918464363916423773324 ≤ (308754306984557170007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946676562694961870872 rfl
  have hInt4 : (308754306984557170007 : Int) * 1099511627776 < ((116321088190 : Int)+1) * 2918464363916423773324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971787801221461902451 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P04AtanRatio) = N3.frac (116321088190) 1099511627776 := root129_rdn_cert (116321088190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116321088190 : Int) * 549755813888 = (58160544095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P04AtanRatio) = q11EdgeS004G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P04AtanUp_exact : rup q11EdgeS004G033082P04AtanRatio = q11EdgeS004G033082P04AtanUp := by
  have hBridge1 : q11EdgeS004G033082P04AtanRatio = N3.frac (308754306984557170007) (2918464363916423773324) := rfl
  have hInt2 : 0 < (2918464363916423773324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116321088191 : Int)-1) * 2918464363916423773324 < (308754306984557170007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946676562694961870871 rfl
  have hInt4 : (308754306984557170007 : Int) * 1099511627776 ≤ (116321088191 : Int) * 2918464363916423773324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1971787801221461902452 rfl
  have hBridge5 : (rup q11EdgeS004G033082P04AtanRatio) = N3.frac (116321088191) 1099511627776 := root129_rup_cert (116321088191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P04AtanUp = N3.frac (116321088191) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116321088191 : Int) * 1099511627776 = (116321088191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P04AtanRatio) = q11EdgeS004G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P04AtanH0 : Rat := ((1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G033082P04AtanH1 : Rat := ((1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G033082P04AtanH2 : Rat := ((18980012929120492984782715201697601435836725973132441816188900834716213637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G033082P04AtanH3 : Rat := ((8965041843799508808593058965252030361822433979839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G033082P04AtanH4 : Rat := ((3294102163935392276120759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P04AtanP1 : Rat := ((3382648889426439369025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082P04AtanP2 : Rat := ((11442313509137923636898405061904440129450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082P04AtanP3 : Rat := ((38705329084154541691144239015940619690680568350254438844891890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082P04AtanP4 : Rat := ((130926538441400224068405085130381596202873652961638052666102885246986913307464312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082P04AtanP5 : Rat := ((442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082P04AtanP6 : Rat := ((1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082P04AtanH6_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 6 0 = q11EdgeS004G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P04AtanH5_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 5 1 = q11EdgeS004G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3382648889426439369025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH6)) = q11EdgeS004G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 5 0 q11EdgeS004G033082P04AtanH6 q11EdgeS004G033082P04AtanH5 q11EdgeS004G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_343e7c1d6b5eb980 : q11EdgeS004G033082P04AtanH4 = N3.frac (3294102163935392276120759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanH4_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 4 2 = q11EdgeS004G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH4 = N3.frac (3294102163935392276120759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_343e7c1d6b5eb980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3382648889426439369025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3382648889426439369025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH5) = N3.frac (-3382648889426439369025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3382648889426439369025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294102163935392276120759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH5)) = N3.frac (3294102163935392276120759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294102163935392276120759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294102163935392276120759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH5)) = q11EdgeS004G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 4 1 q11EdgeS004G033082P04AtanH5 q11EdgeS004G033082P04AtanH4 q11EdgeS004G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d411b01724b22673 : q11EdgeS004G033082P04AtanH3 = N3.frac (8965041843799508808593058965252030361822433979839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanH3_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 3 3 = q11EdgeS004G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH3 = N3.frac (8965041843799508808593058965252030361822433979839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d411b01724b22673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH4 = N3.frac (3294102163935392276120759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_343e7c1d6b5eb980
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3382648889426439369025 : Int) * (3294102163935392276120759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11142791026493285398891562454281546042664089975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH4) = N3.frac (-11142791026493285398891562454281546042664089975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11142791026493285398891562454281546042664089975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8965041843799508808593058965252030361822433979839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH4)) = N3.frac (8965041843799508808593058965252030361822433979839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8965041843799508808593058965252030361822433979839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8965041843799508808593058965252030361822433979839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH4)) = q11EdgeS004G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 3 2 q11EdgeS004G033082P04AtanH4 q11EdgeS004G033082P04AtanH3 q11EdgeS004G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a3c34cf58faa0bd : q11EdgeS004G033082P04AtanH2 = N3.frac (18980012929120492984782715201697601435836725973132441816188900834716213637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanH2_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 2 4 = q11EdgeS004G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH2 = N3.frac (18980012929120492984782715201697601435836725973132441816188900834716213637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a3c34cf58faa0bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH3 = N3.frac (8965041843799508808593058965252030361822433979839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d411b01724b22673
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382648889426439369025 : Int) * (8965041843799508808593058965252030361822433979839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-30325588836589966797285609706862623671549619544773942944323262731086975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH3) = N3.frac (-30325588836589966797285609706862623671549619544773942944323262731086975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-30325588836589966797285609706862623671549619544773942944323262731086975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18980012929120492984782715201697601435836725973132441816188900834716213637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH3)) = N3.frac (18980012929120492984782715201697601435836725973132441816188900834716213637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18980012929120492984782715201697601435836725973132441816188900834716213637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18980012929120492984782715201697601435836725973132441816188900834716213637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH3)) = q11EdgeS004G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 2 3 q11EdgeS004G033082P04AtanH3 q11EdgeS004G033082P04AtanH2 q11EdgeS004G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f480de86e426258 : q11EdgeS004G033082P04AtanH1 = N3.frac (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanH1_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 1 5 = q11EdgeS004G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH1 = N3.frac (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f480de86e426258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH2 = N3.frac (18980012929120492984782715201697601435836725973132441816188900834716213637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a3c34cf58faa0bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382648889426439369025 : Int) * (18980012929120492984782715201697601435836725973132441816188900834716213637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-12840543931197779215937606112010696481647221332713609121258591042707418518329875450259876078785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH2) = N3.frac (-12840543931197779215937606112010696481647221332713609121258591042707418518329875450259876078785) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-12840543931197779215937606112010696481647221332713609121258591042707418518329875450259876078785 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH2)) = N3.frac (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH2)) = q11EdgeS004G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 1 4 q11EdgeS004G033082P04AtanH2 q11EdgeS004G033082P04AtanH1 q11EdgeS004G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e6c0c24149be2dc : q11EdgeS004G033082P04AtanH0 = N3.frac (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanH0_exact : hsum (-q11EdgeS004G033082P04AtanDown ^ 2) 0 6 = q11EdgeS004G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge8 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (-3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P04AtanH0 = N3.frac (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e6c0c24149be2dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P04AtanH1 = N3.frac (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f480de86e426258
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3382648889426439369025 : Int) * (1914554008013060927945195261564421094429386937512547288760642234765623662166544995859522319555391 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-6476263988952318848544498300490783474121681379025798217936576411195976805066993236467633986813352275599704356577163775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH1) = N3.frac (-6476263988952318848544498300490783474121681379025798217936576411195976805066993236467633986813352275599704356577163775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-6476263988952318848544498300490783474121681379025798217936576411195976805066993236467633986813352275599704356577163775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH1)) = N3.frac (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P04AtanDown ^ 2)) * q11EdgeS004G033082P04AtanH1)) = q11EdgeS004G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P04AtanDown ^ 2) 0 5 q11EdgeS004G033082P04AtanH1 q11EdgeS004G033082P04AtanH0 q11EdgeS004G033082P04AtanH1_exact hBridge33
theorem q11EdgeS004G033082P04AtanP0_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bbe2b6e63ccfa617 : q11EdgeS004G033082P04AtanP1 = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP1_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP1 = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bbe2b6e63ccfa617
  have hBridge2 : q11EdgeS004G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP0 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3382648889426439369025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3382648889426439369025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP0 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 0 q11EdgeS004G033082P04AtanP0 q11EdgeS004G033082P04AtanP1 q11EdgeS004G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1716dbfd39d6b87a : q11EdgeS004G033082P04AtanP2 = N3.frac (11442313509137923636898405061904440129450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP2_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP2 = N3.frac (11442313509137923636898405061904440129450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1716dbfd39d6b87a
  have hBridge2 : q11EdgeS004G033082P04AtanP1 = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bbe2b6e63ccfa617
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3382648889426439369025 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11442313509137923636898405061904440129450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP1 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (11442313509137923636898405061904440129450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11442313509137923636898405061904440129450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11442313509137923636898405061904440129450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP1 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 1 q11EdgeS004G033082P04AtanP1 q11EdgeS004G033082P04AtanP2 q11EdgeS004G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72ea12499eecd489 : q11EdgeS004G033082P04AtanP3 = N3.frac (38705329084154541691144239015940619690680568350254438844891890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP3_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP3 = N3.frac (38705329084154541691144239015940619690680568350254438844891890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72ea12499eecd489
  have hBridge2 : q11EdgeS004G033082P04AtanP2 = N3.frac (11442313509137923636898405061904440129450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1716dbfd39d6b87a
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11442313509137923636898405061904440129450625 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (38705329084154541691144239015940619690680568350254438844891890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP2 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (38705329084154541691144239015940619690680568350254438844891890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38705329084154541691144239015940619690680568350254438844891890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (38705329084154541691144239015940619690680568350254438844891890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP2 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 2 q11EdgeS004G033082P04AtanP2 q11EdgeS004G033082P04AtanP3 q11EdgeS004G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_255ad7bbbf8a84d2 : q11EdgeS004G033082P04AtanP4 = N3.frac (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP4_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP4 = N3.frac (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_255ad7bbbf8a84d2
  have hBridge2 : q11EdgeS004G033082P04AtanP3 = N3.frac (38705329084154541691144239015940619690680568350254438844891890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_72ea12499eecd489
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38705329084154541691144239015940619690680568350254438844891890625 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP3 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP3 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 3 q11EdgeS004G033082P04AtanP3 q11EdgeS004G033082P04AtanP4 q11EdgeS004G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_770bbb1bff1e8300 : q11EdgeS004G033082P04AtanP5 = N3.frac (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP5_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP5 = N3.frac (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_770bbb1bff1e8300
  have hBridge2 : q11EdgeS004G033082P04AtanP4 = N3.frac (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_255ad7bbbf8a84d2
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130926538441400224068405085130381596202873652961638052666102885246986913307464312890625 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP4 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP4 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 4 q11EdgeS004G033082P04AtanP4 q11EdgeS004G033082P04AtanP5 q11EdgeS004G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_772989beb24258bb : q11EdgeS004G033082P04AtanP6 = N3.frac (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanP6_exact : (q11EdgeS004G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P04AtanP6 = N3.frac (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_772989beb24258bb
  have hBridge2 : q11EdgeS004G033082P04AtanP5 = N3.frac (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_770bbb1bff1e8300
  have hBridge3 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58160544095 : Int) * (58160544095 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3382648889426439369025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P04AtanDown ^ 2) = (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanDown) := pow_two q11EdgeS004G033082P04AtanDown
  have hBridge10 : (q11EdgeS004G033082P04AtanDown ^ 2) = N3.frac (3382648889426439369025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442878509855250489990919639707460009482798518540282294931874166449777406287490553999888492177408298837890625 : Int) * (3382648889426439369025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P04AtanP5 * (q11EdgeS004G033082P04AtanDown ^ 2)) = N3.frac (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P04AtanP5 * (q11EdgeS004G033082P04AtanDown ^ 2)) = q11EdgeS004G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P04AtanDown ^ 2) 5 q11EdgeS004G033082P04AtanP5 q11EdgeS004G033082P04AtanP6 q11EdgeS004G033082P04AtanP5_exact hBridge19
def q11EdgeS004G033082P04AtanSeries : QI := ⟨((397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005 : Rat) / (9009 * 2 ^ 507)), ((397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G033082P04AtanShifted : QI := ⟨((1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082P04AtanPositive : QI := ⟨((1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082P04AtanValue : QI := ⟨((225920465003 : Rat) / 274877906944), ((451840930007 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d5ce1ea8f20a7947 : q11EdgeS004G033082P04AtanSeries.lo = N3.frac (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98265d98616aceab : q11EdgeS004G033082P04AtanSeries.hi = N3.frac (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanSeries_exact : atser q11EdgeS004G033082P04AtanRatio = q11EdgeS004G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P04AtanRatio q11EdgeS004G033082P04AtanDown q11EdgeS004G033082P04AtanUp q11EdgeS004G033082P04AtanH0 q11EdgeS004G033082P04AtanP6 q11EdgeS004G033082P04AtanSeries
    q11EdgeS004G033082P04AtanDown_exact q11EdgeS004G033082P04AtanUp_exact q11EdgeS004G033082P04AtanH0_exact q11EdgeS004G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04AtanDown = N3.frac (58160544095) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P04AtanUp = N3.frac (116321088191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P04AtanH0 = N3.frac (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e6c0c24149be2dc
  have hBridge7 : q11EdgeS004G033082P04AtanP6 = N3.frac (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_772989beb24258bb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58160544095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58160544095 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (58160544095 : Int) * (1741081514833535623174455488221078776008774914744657692398906132653910275204377291800977902949842426225455860269510739457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (101262248216465245196391222300296805260526981535936529384447526457983667935197770616807457288634941003787409972681037946264904856415 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) = N3.frac (101262248216465245196391222300296805260526981535936529384447526457983667935197770616807457288634941003787409972681037946264904856415) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58160544095 : Int) * (1498102499512699453081895202379769735225247455380396923535197225725267992577222438574655853786155511487863357075994343886962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) = N3.frac (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat)) = N3.frac (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((101262248216465245196391222300296805260526981535936529384447526457983667935197770616807457288634941003787409972681037946264904856415 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) - ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat))) = N3.frac (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((101262248216465245196391222300296805260526981535936529384447526457983667935197770616807457288634941003787409972681037946264904856415 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (87130456481738072553451949564177546621514479385938120269871181531316117437979678331344700733579570326417155836553099303608298895823974609375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (397860275868668752030190258658267913378750628802396624575936950197620249157513072232158703336119988347632533015956707194655842670479033114453698899458883755 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) + ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat))) = N3.frac (397860275868668752030190258658267913378750628802396624575936950197620249157513072232158703336119988347632533015956707194655842670479033114453698899458883755) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116321088191 : Int) * 549755813888 - (58160544095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G033082P04AtanUp - q11EdgeS004G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((397860275868668752030190258658267913378750628802396624575936950197620249157513072232158703336119988347632533015956707194655842670479033114453698899458883755 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) + ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P04AtanUp - q11EdgeS004G033082P04AtanDown)) = N3.frac (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P04AtanSeries.lo = N3.frac (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5ce1ea8f20a7947
  have hBridge52 : q11EdgeS004G033082P04AtanSeries.hi = N3.frac (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98265d98616aceab
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) - ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat))) = q11EdgeS004G033082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanH0) + ((q11EdgeS004G033082P04AtanDown * q11EdgeS004G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P04AtanUp - q11EdgeS004G033082P04AtanDown)) = q11EdgeS004G033082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b130dfaf947a7f5e : q11EdgeS004G033082P04AtanShifted.lo = N3.frac (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72e9deb0d4a8ad90 : q11EdgeS004G033082P04AtanShifted.hi = N3.frac (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanShifted_exact : atanS q11EdgeS004G033082P04AtanReduced = q11EdgeS004G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P04AtanReduced q11EdgeS004G033082P04AtanRatio q11EdgeS004G033082P04AtanIndex q11EdgeS004G033082P04AtanSeries q11EdgeS004G033082P04AtanShifted
    q11EdgeS004G033082P04AtanIndex_exact q11EdgeS004G033082P04AtanRatio_exact q11EdgeS004G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P04AtanSeries.lo = N3.frac (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5ce1ea8f20a7947
  have hBridge9 : q11EdgeS004G033082P04AtanSeries.hi = N3.frac (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98265d98616aceab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (397860275868547989217506569689708828976654678722779205507508039962926207699910668093389663501952744592415791731484293016666380074844232012184086870650290005 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P04AtanSeries.lo) = N3.frac (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (397860275872101837075331466423467719218985813769253206688640651991820706316847175503036055444477390408484461625353543232555348562283853770324634954430120107 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P04AtanSeries.hi) = N3.frac (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P04AtanShifted.lo = N3.frac (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b130dfaf947a7f5e
  have hBridge21 : q11EdgeS004G033082P04AtanShifted.hi = N3.frac (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72e9deb0d4a8ad90
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P04AtanSeries.lo) = q11EdgeS004G033082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P04AtanSeries.hi) = q11EdgeS004G033082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6890ce36bbb12636 : q11EdgeS004G033082P04AtanPositive.lo = N3.frac (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2a08deabb598943 : q11EdgeS004G033082P04AtanPositive.hi = N3.frac (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P04AtanPositive_exact : atanP q11EdgeS004G033082P04AtanMagnitude = q11EdgeS004G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P04AtanMagnitude q11EdgeS004G033082P04AtanReduced q11EdgeS004G033082P04AtanShifted q11EdgeS004G033082P04AtanPositive
    q11EdgeS004G033082P04AtanReduced_exact q11EdgeS004G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04AtanMagnitude = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (429903781388480943331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30287368600980943330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082P04AtanShifted.lo = N3.frac (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b130dfaf947a7f5e
  have hBridge24 : q11EdgeS004G033082P04AtanShifted.hi = N3.frac (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72e9deb0d4a8ad90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1347968484550431051486470228895524412253671973783313359809316712529484451247259027545170531127531504766206063615391157846938796164034081998666269655684077027115090851323303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P04AtanShifted.hi) = N3.frac (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1347968484548736444771458816437087664687439013667999762702998459375887024420277128370790617405437784764803484037289498431447774164191111193905828361204596791648023181337177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P04AtanShifted.lo) = N3.frac (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082P04AtanPositive.lo = N3.frac (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6890ce36bbb12636
  have hBridge46 : q11EdgeS004G033082P04AtanPositive.hi = N3.frac (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2a08deabb598943
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P04AtanShifted.hi) = q11EdgeS004G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P04AtanShifted.lo) = q11EdgeS004G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082P04AtanValue_exact : atanI q11EdgeS004G033082P04AtanArgument = q11EdgeS004G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P04AtanArgument q11EdgeS004G033082P04AtanMagnitude q11EdgeS004G033082P04AtanPositive q11EdgeS004G033082P04AtanValue
    q11EdgeS004G033082P04AtanMagnitude_exact q11EdgeS004G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04AtanArgument = N3.frac (429903781388480943331) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (429903781388480943331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429903781388480943331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P04AtanPositive.lo = N3.frac (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6890ce36bbb12636
  have hBridge10 : q11EdgeS004G033082P04AtanPositive.hi = N3.frac (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2a08deabb598943
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (903681860012 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 730866459464249502514667528653591936950687785336623955072686174321107023967964887626996326052017773209234894257982505835430582488271500575347033329459497478395831204708352 rfl
  have hInt13 : (1479347552859297577660620668060700985320721680261111268839094216019419009956928185908028437097552400444569916120674893716809887363765246053958702509674192521650158139417177 : Int) * 1099511627776 < ((903681860012 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1069058832682744034286408275711632718952615937368574451205083108831851311713780294559489285627918173554213478380273639167135229536989821813412531187916502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P04AtanPositive.lo) = N3.frac (903681860012) 1099511627776 := root129_rdn_cert (903681860012 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((903681860014 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 794180964874788151524972052735886717686605320806106227046235161225622775404998483734933027712943469884764443279490665286172584405836793994120904198095546286329696782123007 rfl
  have hInt17 : (1479347552860992184384631706979872700570960019398250989224928987786542428815298931498173142498054846356904923757176232866118151226799497583731972864279979369061023631990183 : Int) * 1099511627776 ≤ (903681860014 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1005744327272205385276103751629337938216698401899092179231534121927335560276746698451552583966992476878683929358765479716393227619424528394638660319280453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G033082P04AtanPositive.hi) = N3.frac (903681860014) 1099511627776 := root129_rup_cert (903681860014 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P04AtanValue.lo = N3.frac (225920465003) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G033082P04AtanValue.hi = N3.frac (451840930007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903681860012 : Int) * 274877906944 = (225920465003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P04AtanPositive.lo) = q11EdgeS004G033082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (903681860014 : Int) * 549755813888 = (451840930007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P04AtanPositive.hi) = q11EdgeS004G033082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P04 : EV := ⟨⟨((70856473449 : Rat) / 549755813888), ((70856473451 : Rat) / 549755813888)⟩, ⟨((98657431147 : Rat) / 274877906944), ((394629724589 : Rat) / 1099511627776)⟩, ⟨((225920465003 : Rat) / 274877906944), ((451840930007 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G033082P04AtU_exact : edge q11EdgeS004G033082P04U q11EdgeS004G033082Y = q11EdgeS004G033082P04 := by
  refine q11Edge082_exact q11EdgeS004G033082P04U q11EdgeS004G033082Y q11EdgeS004G033082P04LogArgument q11EdgeS004G033082P04AtanArgument q11EdgeS004G033082P04LogValue q11EdgeS004G033082P04AtanValue q11EdgeS004G033082P04
    q11EdgeS004G033082P04LogArgument_exact q11EdgeS004G033082P04AtanArgument_exact q11EdgeS004G033082P04LogValue_exact q11EdgeS004G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P04U = N3.frac (429903781388480943331) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (429903781388480943331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429903781388480943331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P04LogValue.lo = N3.frac (98657431147) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G033082P04LogValue.hi = N3.frac (394629724589) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (98657431147 : Int) * (274877906944 : Int) = (98657431147 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) = N3.frac (98657431147) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (394629724589 : Int) * (1099511627776 : Int) = (394629724589 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) = N3.frac (394629724589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P04AtanValue.lo = N3.frac (225920465003) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G033082P04AtanValue.hi = N3.frac (451840930007) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((98657431147 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-176220475797 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-176220475797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (112685199026544563592028487680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (429903781388480943331 : Int) * (-176220475797 : Int) * (112685199026544563592028487680000 : Int) = (-75757848903207585128856214059807 : Int) * 409946365931480845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (-75757848903207585128856214059807) (112685199026544563592028487680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (225920465003 : Int) * (704282493915903522450178048 : Int) = (564259536248642471411640625 : Int) * 81989273186296169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.lo) = N3.frac (564259536248642471411640625) (704282493915903522450178048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (112685199026544563592028487680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (112685199026544563592028487680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75757848903207585128856214059807 : Int) * 704282493915903522450178048 + (564259536248642471411640625 : Int) * 112685199026544563592028487680000) * (112685199026544563592028487680000 : Int) = (14523676896575210297006285940193 : Int) * 112685199026544563592028487680000 * 704282493915903522450178048 := rfl
  have hBridge57 : ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.lo)) = N3.frac (14523676896575210297006285940193) (112685199026544563592028487680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((394629724589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-704881903187 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-704881903187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (429903781388480943331 : Int) * (-704881903187 : Int) * (450740796106178254368113950720000 : Int) = (-303031395612400436734036375295897 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (-303031395612400436734036375295897) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (451840930007 : Int) * (1408564987831807044900356096 : Int) = (1128519072499782545403203125 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.hi) = N3.frac (1128519072499782545403203125) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-303031395612400436734036375295897 : Int) * 1408564987831807044900356096 + (1128519072499782545403203125 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (58094707587529977794988624704103 : Int) * 450740796106178254368113950720000 * 1408564987831807044900356096 := rfl
  have hBridge77 : ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.hi)) = N3.frac (58094707587529977794988624704103) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (112685199026544563592028487680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (141712946898 : Int) * 112685199026544563592028487680000 ≤ (14523676896575210297006285940193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6822440523180663106620796960768 rfl
  have hInt80 : (14523676896575210297006285940193 : Int) * 1099511627776 < ((141712946898 : Int)+1) * 112685199026544563592028487680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105862758503363900485407690719231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.lo))) = N3.frac (141712946898) 1099511627776 := root129_rdn_cert (141712946898 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((141712946902 : Int)-1) * 450740796106178254368113950720000 < (58094707587529977794988624704103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26517365255674357911165157244927 rfl
  have hInt84 : (58094707587529977794988624704103 : Int) * 1099511627776 ≤ (141712946902 : Int) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424223430850503896456948793475072 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.hi))) = N3.frac (141712946902) 1099511627776 := root129_rup_cert (141712946902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P04.g.lo = N3.frac (70856473449) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (141712946898 : Int) * 549755813888 = (70856473449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.lo))) = q11EdgeS004G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P04.g.hi = N3.frac (70856473451) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (141712946902 : Int) * 549755813888 = (70856473451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P04AtanValue.hi))) = q11EdgeS004G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P04.l.lo = N3.frac (98657431147) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (98657431147 : Int) * 274877906944 = (98657431147 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.lo) = q11EdgeS004G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P04.l.hi = N3.frac (394629724589) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (394629724589 : Int) * 1099511627776 = (394629724589 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P04LogValue.hi) = q11EdgeS004G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P04.a.lo = N3.frac (225920465003) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (225920465003 : Int) * 274877906944 = (225920465003 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G033082P04AtanValue.lo = q11EdgeS004G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P04.a.hi = N3.frac (451840930007) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (451840930007 : Int) * 549755813888 = (451840930007 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G033082P04AtanValue.hi = q11EdgeS004G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P04_exact : edge (q11EdgeS004G033082X - pinnedEdge 4) q11EdgeS004G033082Y = q11EdgeS004G033082P04 := by
  rw [q11EdgeS004G033082P04U_exact]
  exact q11EdgeS004G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
