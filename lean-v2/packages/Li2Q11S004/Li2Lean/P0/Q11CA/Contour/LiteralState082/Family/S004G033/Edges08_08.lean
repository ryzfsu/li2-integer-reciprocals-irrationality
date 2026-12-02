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
def q11EdgeS004G033082P08U : Rat := ((224930598422740520831 : Rat) / 409946365931480845000)
def q11EdgeS004G033082P08LogArgument : Rat := ((210287051475961753997562371828465144930561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082P08AtanArgument : Rat := ((224930598422740520831 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082P08U_exact : q11EdgeS004G033082X - pinnedEdge 8 = q11EdgeS004G033082P08U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (40 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (224930598422740520831 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 8) = N3.frac (224930598422740520831) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P08U = N3.frac (224930598422740520831) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (224930598422740520831 : Int) * 409946365931480845000 = (224930598422740520831 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 8) = q11EdgeS004G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P08LogArgument_exact : q11EdgeS004G033082P08U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P08LogArgument := by
  have hBridge1 : q11EdgeS004G033082P08U = N3.frac (224930598422740520831) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (224930598422740520831 : Int) * (224930598422740520831 : Int) * (168056022940427598817413414601914025000000 : Int) = (50593774106812160477406121828465144930561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082P08U * q11EdgeS004G033082P08U) = N3.frac (50593774106812160477406121828465144930561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08U ^ 2) = (q11EdgeS004G033082P08U * q11EdgeS004G033082P08U) := pow_two q11EdgeS004G033082P08U
  have hBridge8 : (q11EdgeS004G033082P08U ^ 2) = N3.frac (50593774106812160477406121828465144930561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((50593774106812160477406121828465144930561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P08U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P08LogArgument = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 = (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P08U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P08AtanArgument_exact : q11EdgeS004G033082P08U / q11EdgeS004G033082Y = q11EdgeS004G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P08U = N3.frac (224930598422740520831) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (224930598422740520831 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (224930598422740520831 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P08U / q11EdgeS004G033082Y) = N3.frac (224930598422740520831) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P08AtanArgument = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224930598422740520831 : Int) * 399616412787500000000 = (224930598422740520831 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P08U / q11EdgeS004G033082Y) = q11EdgeS004G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P08LogK : Int := 0
def q11EdgeS004G033082P08LogDown : Rat := ((687904706487 : Rat) / 549755813888)
def q11EdgeS004G033082P08LogUp : Rat := ((1375809412975 : Rat) / 1099511627776)
def q11EdgeS004G033082P08LogY : Rat := ((138148892599 : Rat) / 1237660520375)
theorem q11EdgeS004G033082P08LogK_exact : logRed q11EdgeS004G033082P08LogArgument = q11EdgeS004G033082P08LogK := by
  have hBridge1 : q11EdgeS004G033082P08LogArgument = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23093241855051023037078880965665434272959 : Int) * 210287051475961753997562371828465144930561 + (28896374278959197963935639448522136737663 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P08LogArgument.num = (210287051475961753997562371828465144930561 : Int) ∧ q11EdgeS004G033082P08LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (-23093241855051023037078880965665434272959) (28896374278959197963935639448522136737663) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 210287051475961753997562371828465144930561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (210287051475961753997562371828465144930561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 210287051475961753997562371828465144930561 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (210287051475961753997562371828465144930561 : Int) * 1 * (336112045880855197634826829203828050000000 : Int) = (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P08LogArgument / pow2z (1 : Int)) = N3.frac (210287051475961753997562371828465144930561) (336112045880855197634826829203828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (210287051475961753997562371828465144930561 : Int) * 3 ≤ (4 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713587029095535528546620201329916765208317 rfl
  have hBridge42 : (q11EdgeS004G033082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (336112045880855197634826829203828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336112045880855197634826829203828049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (210287051475961753997562371828465144930561 : Int) * 3 < (2 : Int) * 336112045880855197634826829203828050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41362937333825133276966542922260665208316 rfl
  have hBridge46 : (q11EdgeS004G033082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 210287051475961753997562371828465144930561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G033082P08LogDown_exact : rdn (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK) = q11EdgeS004G033082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogArgument = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210287051475961753997562371828465144930561 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK) = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375809412974 : Int) * 168056022940427598817413414601914025000000 ≤ (210287051475961753997562371828465144930561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135439371445952032670862322213319248862336 rfl
  have hInt18 : (210287051475961753997562371828465144930561 : Int) * 1099511627776 < ((1375809412974 : Int)+1) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32616651494475566146551092388594776137663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK)) = N3.frac (1375809412974) 1099511627776 := root129_rdn_cert (1375809412974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P08LogDown = N3.frac (687904706487) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375809412974 : Int) * 549755813888 = (687904706487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK)) = q11EdgeS004G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P08LogUp_exact : rup (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK) = q11EdgeS004G033082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogArgument = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210287051475961753997562371828465144930561 : Int) * 1 * (168056022940427598817413414601914025000000 : Int) = (210287051475961753997562371828465144930561 : Int) * 168056022940427598817413414601914025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK) = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168056022940427598817413414601914025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375809412975 : Int)-1) * 168056022940427598817413414601914025000000 < (210287051475961753997562371828465144930561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135439371445952032670862322213319248862335 rfl
  have hInt18 : (210287051475961753997562371828465144930561 : Int) * 1099511627776 ≤ (1375809412975 : Int) * 168056022940427598817413414601914025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32616651494475566146551092388594776137664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK)) = N3.frac (1375809412975) 1099511627776 := root129_rup_cert (1375809412975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P08LogUp = N3.frac (1375809412975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375809412975 : Int) * 1099511627776 = (1375809412975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P08LogArgument / pow2z q11EdgeS004G033082P08LogK)) = q11EdgeS004G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P08LogY_exact : logCoordinate q11EdgeS004G033082P08LogDown = q11EdgeS004G033082P08LogY := by
  have hBridge1 : q11EdgeS004G033082P08LogDown = N3.frac (687904706487) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((687904706487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (138148892599 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P08LogDown - (1 : Rat)) = N3.frac (138148892599) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((687904706487 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1237660520375 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P08LogDown + (1 : Rat)) = N3.frac (1237660520375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138148892599 : Int) * 549755813888 * (1237660520375 : Int) = (138148892599 : Int) * 549755813888 * (1237660520375 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P08LogDown - (1 : Rat)) / (q11EdgeS004G033082P08LogDown + (1 : Rat))) = N3.frac (138148892599) (1237660520375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P08LogDown = ((q11EdgeS004G033082P08LogDown - (1 : Rat)) / (q11EdgeS004G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P08LogDown = N3.frac (138148892599) (1237660520375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt23 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138148892599 : Int) * 1237660520375 = (138148892599 : Int) * 1237660520375 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P08LogDown = q11EdgeS004G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P08LogH0 : Rat := ((5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188 : Rat) / 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125)
def q11EdgeS004G033082P08LogH1 : Rat := ((1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663 : Rat) / 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125)
def q11EdgeS004G033082P08LogH2 : Rat := ((502640926427158579348498803977359393789556323584855650292572241856417937888 : Rat) / 2490820671458043738767164109682189128076823134987007490665650318145751953125)
def q11EdgeS004G033082P08LogH3 : Rat := ((234569808854643347592414208754638665912130127094863 : Rat) / 1626070555319671647736459542503999782008391845703125)
def q11EdgeS004G033082P08LogH4 : Rat := ((17021605249381044024320084 : Rat) / 151648552805796663223921875)
def q11EdgeS004G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P08LogP1 : Rat := ((19085116526330036974801 : Rat) / 1531803563694915790140625)
def q11EdgeS004G033082P08LogP2 : Rat := ((364241672823595896920040145727387795908989601 : Rat) / 2346422157748443936127647247480519165957275390625)
def q11EdgeS004G033082P08LogP3 : Rat := ((6951594769583708354849605891355223397600710879821216257834608044401 : Rat) / 3594257823171780286821304631576030487845343629129880938911472320556640625)
def q11EdgeS004G033082P08LogP4 : Rat := ((132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201 : Rat) / 5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625)
def q11EdgeS004G033082P08LogP5 : Rat := ((2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001 : Rat) / 8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625)
def q11EdgeS004G033082P08LogP6 : Rat := ((48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801 : Rat) / 12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625)
theorem q11EdgeS004G033082P08LogH6_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 6 0 = q11EdgeS004G033082P08LogH6 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P08LogH5_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 5 1 = q11EdgeS004G033082P08LogH5 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1531803563694915790140625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH6)) = q11EdgeS004G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 5 0 q11EdgeS004G033082P08LogH6 q11EdgeS004G033082P08LogH5 q11EdgeS004G033082P08LogH6_exact hBridge32
theorem q11EdgeS004G033082P08LogH4_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 4 2 = q11EdgeS004G033082P08LogH4 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH4 = N3.frac (17021605249381044024320084) (151648552805796663223921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16849839200644073691546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (1 : Int) * (16849839200644073691546875 : Int) = (19085116526330036974801 : Int) * 1531803563694915790140625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH5) = N3.frac (19085116526330036974801) (16849839200644073691546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16849839200644073691546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151648552805796663223921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16849839200644073691546875 + (19085116526330036974801 : Int) * 9) * (151648552805796663223921875 : Int) = (17021605249381044024320084 : Int) * 9 * 16849839200644073691546875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH5)) = N3.frac (17021605249381044024320084) (151648552805796663223921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151648552805796663223921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151648552805796663223921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17021605249381044024320084 : Int) * 151648552805796663223921875 = (17021605249381044024320084 : Int) * 151648552805796663223921875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH5)) = q11EdgeS004G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 4 1 q11EdgeS004G033082P08LogH5 q11EdgeS004G033082P08LogH4 q11EdgeS004G033082P08LogH5_exact hBridge32
theorem q11EdgeS004G033082P08LogH3_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 3 3 = q11EdgeS004G033082P08LogH3 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH3 = N3.frac (234569808854643347592414208754638665912130127094863) (1626070555319671647736459542503999782008391845703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH4 = N3.frac (17021605249381044024320084) (151648552805796663223921875) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151648552805796663223921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232295793617095949676637077500571397429770263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (17021605249381044024320084 : Int) * (232295793617095949676637077500571397429770263671875 : Int) = (324859319649628273682447322009609783194266203284 : Int) * 1531803563694915790140625 * 151648552805796663223921875 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH4) = N3.frac (324859319649628273682447322009609783194266203284) (232295793617095949676637077500571397429770263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232295793617095949676637077500571397429770263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1626070555319671647736459542503999782008391845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232295793617095949676637077500571397429770263671875 + (324859319649628273682447322009609783194266203284 : Int) * 7) * (1626070555319671647736459542503999782008391845703125 : Int) = (234569808854643347592414208754638665912130127094863 : Int) * 7 * 232295793617095949676637077500571397429770263671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH4)) = N3.frac (234569808854643347592414208754638665912130127094863) (1626070555319671647736459542503999782008391845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1626070555319671647736459542503999782008391845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1626070555319671647736459542503999782008391845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234569808854643347592414208754638665912130127094863 : Int) * 1626070555319671647736459542503999782008391845703125 = (234569808854643347592414208754638665912130127094863 : Int) * 1626070555319671647736459542503999782008391845703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH4)) = q11EdgeS004G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 3 2 q11EdgeS004G033082P08LogH4 q11EdgeS004G033082P08LogH3 q11EdgeS004G033082P08LogH4_exact hBridge32
theorem q11EdgeS004G033082P08LogH2_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 2 4 = q11EdgeS004G033082P08LogH2 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH2 = N3.frac (502640926427158579348498803977359393789556323584855650292572241856417937888) (2490820671458043738767164109682189128076823134987007490665650318145751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH3 = N3.frac (234569808854643347592414208754638665912130127094863) (1626070555319671647736459542503999782008391845703125) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1626070555319671647736459542503999782008391845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (234569808854643347592414208754638665912130127094863 : Int) * (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) = (4476792135549831595065982040921568174191696587454152159442178227267547263 : Int) * 1531803563694915790140625 * 1626070555319671647736459542503999782008391845703125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH3) = N3.frac (4476792135549831595065982040921568174191696587454152159442178227267547263) (2490820671458043738767164109682189128076823134987007490665650318145751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2490820671458043738767164109682189128076823134987007490665650318145751953125 + (4476792135549831595065982040921568174191696587454152159442178227267547263 : Int) * 5) * (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) = (502640926427158579348498803977359393789556323584855650292572241856417937888 : Int) * 5 * 2490820671458043738767164109682189128076823134987007490665650318145751953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH3)) = N3.frac (502640926427158579348498803977359393789556323584855650292572241856417937888) (2490820671458043738767164109682189128076823134987007490665650318145751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502640926427158579348498803977359393789556323584855650292572241856417937888 : Int) * 2490820671458043738767164109682189128076823134987007490665650318145751953125 = (502640926427158579348498803977359393789556323584855650292572241856417937888 : Int) * 2490820671458043738767164109682189128076823134987007490665650318145751953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH3)) = q11EdgeS004G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 2 3 q11EdgeS004G033082P08LogH3 q11EdgeS004G033082P08LogH2 q11EdgeS004G033082P08LogH3_exact hBridge32
theorem q11EdgeS004G033082P08LogH1_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 1 5 = q11EdgeS004G033082P08LogH1 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH1 = N3.frac (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663) (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH2 = N3.frac (502640926427158579348498803977359393789556323584855650292572241856417937888) (2490820671458043738767164109682189128076823134987007490665650318145751953125) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2490820671458043738767164109682189128076823134987007490665650318145751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (502640926427158579348498803977359393789556323584855650292572241856417937888 : Int) * (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) = (9592960651764804428715908268094007755019857558279776570987192434343623038812149021514866239160288 : Int) * 1531803563694915790140625 * 2490820671458043738767164109682189128076823134987007490665650318145751953125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH2) = N3.frac (9592960651764804428715908268094007755019857558279776570987192434343623038812149021514866239160288) (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 + (9592960651764804428715908268094007755019857558279776570987192434343623038812149021514866239160288 : Int) * 3) * (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) = (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663 : Int) * 3 * 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH2)) = N3.frac (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663) (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663 : Int) * 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 = (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663 : Int) * 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH2)) = q11EdgeS004G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 1 4 q11EdgeS004G033082P08LogH2 q11EdgeS004G033082P08LogH1 q11EdgeS004G033082P08LogH2_exact hBridge32
theorem q11EdgeS004G033082P08LogH0_exact : hsum (q11EdgeS004G033082P08LogY ^ 2) 0 6 = q11EdgeS004G033082P08LogH0 := by
  have hBridge1 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt2 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge6 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge8 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P08LogH0 = N3.frac (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188) (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P08LogH1 = N3.frac (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663) (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125) := rfl
  have hInt19 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19085116526330036974801 : Int) * (1281408954339896277448133169641635667132192716119913979432623393273387736433461353692897770291894663 : Int) * (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) = (24455839211459646200624499571085445599949155001910727197953928623020421883735077762019847079028340926378995863307077387063 : Int) * 1531803563694915790140625 * 3815447981064394419058251784120624978131518575684902608584908602517132340183947614014148712158203125 := rfl
  have hBridge23 : ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH1) = N3.frac (24455839211459646200624499571085445599949155001910727197953928623020421883735077762019847079028340926378995863307077387063) (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 + (24455839211459646200624499571085445599949155001910727197953928623020421883735077762019847079028340926378995863307077387063 : Int) * 1) * (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) = (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188 : Int) * 1 * 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH1)) = N3.frac (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188) (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188 : Int) * 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 = (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188 : Int) * 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P08LogY ^ 2) * q11EdgeS004G033082P08LogH1)) = q11EdgeS004G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 0 5 q11EdgeS004G033082P08LogH1 q11EdgeS004G033082P08LogH0 q11EdgeS004G033082P08LogH1_exact hBridge32
theorem q11EdgeS004G033082P08LogP0_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P08LogP0 := by
  have hBridge1 : q11EdgeS004G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P08LogP1_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P08LogP1 := by
  have hBridge1 : q11EdgeS004G033082P08LogP1 = N3.frac (19085116526330036974801) (1531803563694915790140625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19085116526330036974801 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP0 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19085116526330036974801 : Int) * 1531803563694915790140625 = (19085116526330036974801 : Int) * 1531803563694915790140625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP0 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 0 q11EdgeS004G033082P08LogP0 q11EdgeS004G033082P08LogP1 q11EdgeS004G033082P08LogP0_exact hBridge19
theorem q11EdgeS004G033082P08LogP2_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P08LogP2 := by
  have hBridge1 : q11EdgeS004G033082P08LogP2 = N3.frac (364241672823595896920040145727387795908989601) (2346422157748443936127647247480519165957275390625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP1 = N3.frac (19085116526330036974801) (1531803563694915790140625) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2346422157748443936127647247480519165957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19085116526330036974801 : Int) * (19085116526330036974801 : Int) * (2346422157748443936127647247480519165957275390625 : Int) = (364241672823595896920040145727387795908989601 : Int) * 1531803563694915790140625 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP1 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (364241672823595896920040145727387795908989601) (2346422157748443936127647247480519165957275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2346422157748443936127647247480519165957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2346422157748443936127647247480519165957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364241672823595896920040145727387795908989601 : Int) * 2346422157748443936127647247480519165957275390625 = (364241672823595896920040145727387795908989601 : Int) * 2346422157748443936127647247480519165957275390625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP1 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 1 q11EdgeS004G033082P08LogP1 q11EdgeS004G033082P08LogP2 q11EdgeS004G033082P08LogP1_exact hBridge19
theorem q11EdgeS004G033082P08LogP3_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P08LogP3 := by
  have hBridge1 : q11EdgeS004G033082P08LogP3 = N3.frac (6951594769583708354849605891355223397600710879821216257834608044401) (3594257823171780286821304631576030487845343629129880938911472320556640625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP2 = N3.frac (364241672823595896920040145727387795908989601) (2346422157748443936127647247480519165957275390625) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (2346422157748443936127647247480519165957275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3594257823171780286821304631576030487845343629129880938911472320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364241672823595896920040145727387795908989601 : Int) * (19085116526330036974801 : Int) * (3594257823171780286821304631576030487845343629129880938911472320556640625 : Int) = (6951594769583708354849605891355223397600710879821216257834608044401 : Int) * 2346422157748443936127647247480519165957275390625 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP2 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (6951594769583708354849605891355223397600710879821216257834608044401) (3594257823171780286821304631576030487845343629129880938911472320556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3594257823171780286821304631576030487845343629129880938911472320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3594257823171780286821304631576030487845343629129880938911472320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6951594769583708354849605891355223397600710879821216257834608044401 : Int) * 3594257823171780286821304631576030487845343629129880938911472320556640625 = (6951594769583708354849605891355223397600710879821216257834608044401 : Int) * 3594257823171780286821304631576030487845343629129880938911472320556640625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP2 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 2 q11EdgeS004G033082P08LogP2 q11EdgeS004G033082P08LogP3 q11EdgeS004G033082P08LogP2_exact hBridge19
theorem q11EdgeS004G033082P08LogP4_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P08LogP4 := by
  have hBridge1 : q11EdgeS004G033082P08LogP4 = N3.frac (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201) (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP3 = N3.frac (6951594769583708354849605891355223397600710879821216257834608044401) (3594257823171780286821304631576030487845343629129880938911472320556640625) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (3594257823171780286821304631576030487845343629129880938911472320556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6951594769583708354849605891355223397600710879821216257834608044401 : Int) * (19085116526330036974801 : Int) * (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 : Int) = (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201 : Int) * 3594257823171780286821304631576030487845343629129880938911472320556640625 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP3 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201) (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201 : Int) * 5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 = (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201 : Int) * 5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP3 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 3 q11EdgeS004G033082P08LogP3 q11EdgeS004G033082P08LogP4 q11EdgeS004G033082P08LogP3_exact hBridge19
theorem q11EdgeS004G033082P08LogP5_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P08LogP5 := by
  have hBridge1 : q11EdgeS004G033082P08LogP5 = N3.frac (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001) (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP4 = N3.frac (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201) (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132671996221331477771300347397260167147681180970037565748322396252402198924901684726139201 : Int) * (19085116526330036974801 : Int) * (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 : Int) = (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001 : Int) * 5505696942372863519564576889062950906394687699401013865201888315320537287422723829746246337890625 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP4 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001) (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001 : Int) * 8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 = (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001 : Int) * 8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP4 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 4 q11EdgeS004G033082P08LogP4 q11EdgeS004G033082P08LogP5 q11EdgeS004G033082P08LogP4_exact hBridge19
theorem q11EdgeS004G033082P08LogP6_exact : (q11EdgeS004G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P08LogP6 := by
  have hBridge1 : q11EdgeS004G033082P08LogP6 = N3.frac (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801) (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625) := rfl
  have hBridge2 : q11EdgeS004G033082P08LogP5 = N3.frac (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001) (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625) := rfl
  have hBridge3 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hInt4 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge8 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge10 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge9.trans hBridge8
  have hInt11 : (8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532060507664929604410743852768865847546684489231820958873509530315544133300358577454375815794898976066455274001 : Int) * (19085116526330036974801 : Int) * (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 : Int) = (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801 : Int) * 8433646196950953754765600647035666267027153616087703930172945270402057806875239266226075276400320091284811496734619140625 * 1531803563694915790140625 := rfl
  have hBridge15 : (q11EdgeS004G033082P08LogP5 * (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801) (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801 : Int) * 12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 = (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801 : Int) * 12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 := rfl
  have hBridge19 : (q11EdgeS004G033082P08LogP5 * (q11EdgeS004G033082P08LogY ^ 2)) = q11EdgeS004G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08LogY ^ 2) 5 q11EdgeS004G033082P08LogP5 q11EdgeS004G033082P08LogP6 q11EdgeS004G033082P08LogP5_exact hBridge19
def q11EdgeS004G033082P08LogPositive : QI := ⟨((123242122795 : Rat) / 549755813888), ((246484245593 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P08LogPositive_exact : logPos q11EdgeS004G033082P08LogArgument q11EdgeS004G033082P08LogK = q11EdgeS004G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P08LogArgument q11EdgeS004G033082P08LogK q11EdgeS004G033082P08LogDown q11EdgeS004G033082P08LogUp q11EdgeS004G033082P08LogY q11EdgeS004G033082P08LogH0 q11EdgeS004G033082P08LogP6 q11EdgeS004G033082P08LogPositive
    q11EdgeS004G033082P08LogDown_exact q11EdgeS004G033082P08LogUp_exact q11EdgeS004G033082P08LogY_exact q11EdgeS004G033082P08LogH0_exact q11EdgeS004G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08LogDown = N3.frac (687904706487) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P08LogUp = N3.frac (1375809412975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P08LogY = N3.frac (138148892599) (1237660520375) := rfl
  have hBridge7 : q11EdgeS004G033082P08LogH0 = N3.frac (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188) (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125) := rfl
  have hBridge8 : q11EdgeS004G033082P08LogP6 = N3.frac (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801) (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (687904706487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687904706486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1237660520375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237660520374 rfl
  have hInt15 : (0 : Int) * 1237660520375 ≤ (138148892599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138148892599 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138148892599 : Int) * (5868972653698470598253185747966802168649766610950689550807805001011646482048275889256690013624450164186753363100398141840188 : Int) * (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) = (810792072802258034808638634905463235414276892382643028039539006775693036196643447358043686634440012452663706537458952551219300233968612 : Int) * 1237660520375 * 5844516814487010952052561248395716723049817455948778823609851072388626060164540811494670166545421823260374367237091064453125 := rfl
  have hBridge21 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0) = N3.frac (810792072802258034808638634905463235414276892382643028039539006775693036196643447358043686634440012452663706537458952551219300233968612) (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (810792072802258034808638634905463235414276892382643028039539006775693036196643447358043686634440012452663706537458952551219300233968612 : Int) * (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) = (1621584145604516069617277269810926470828553784765286056079078013551386072393286894716087373268880024905327413074917905102438600467937224 : Int) * 1 * 7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) = N3.frac (1621584145604516069617277269810926470828553784765286056079078013551386072393286894716087373268880024905327413074917905102438600467937224) (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15988951720897389691869433886121752169927515624116897832585488721734098914241286856149121941061929555495896523294063480144668423605253337882459163665771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138148892599 : Int) * (48324669840503571253728947635634340012680168533750209843713683130294769455336204993001012721833532312471068915224728641892861587448801 : Int) * (15988951720897389691869433886121752169927515624116897832585488721734098914241286856149121941061929555495896523294063480144668423605253337882459163665771484375 : Int) = (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 1237660520375 * 12918689299431544608518824417156970486134317099988394976103657734590441055492237451623271377116564071282798126713304374148719944059848785400390625 := rfl
  have hBridge31 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) = N3.frac (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799) (15988951720897389691869433886121752169927515624116897832585488721734098914241286856149121941061929555495896523294063480144668423605253337882459163665771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1237660520375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (138148892599 : Int) * (138148892599 : Int) * (1531803563694915790140625 : Int) = (19085116526330036974801 : Int) * 1237660520375 * 1237660520375 := rfl
  have hBridge36 : (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) = N3.frac (19085116526330036974801) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082P08LogY ^ 2) = (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogY) := pow_two q11EdgeS004G033082P08LogY
  have hBridge38 : (q11EdgeS004G033082P08LogY ^ 2) = N3.frac (19085116526330036974801) (1531803563694915790140625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1531803563694915790140625 - (19085116526330036974801 : Int) * 1) * (1531803563694915790140625 : Int) = (1512718447168585753165824 : Int) * 1 * 1531803563694915790140625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2)) = N3.frac (1512718447168585753165824) (1531803563694915790140625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15988951720897389691869433886121752169927515624116897832585488721734098914241286856149121941061929555495896523294063480144668423605253337882459163665771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1531803563694915790140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15789741447491884176494779546309680219377142807615716298968064751934152061577893611251396737172081261879389578024530696056064000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1512718447168585753165824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 1531803563694915790140625 * (15789741447491884176494779546309680219377142807615716298968064751934152061577893611251396737172081261879389578024530696056064000000000000000000000000000000000 : Int) = (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 15988951720897389691869433886121752169927515624116897832585488721734098914241286856149121941061929555495896523294063480144668423605253337882459163665771484375 * (1512718447168585753165824 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))) = N3.frac (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799) (15789741447491884176494779546309680219377142807615716298968064751934152061577893611251396737172081261879389578024530696056064000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15789741447491884176494779546309680219377142807615716298968064751934152061577893611251396737172081261879389578024530696056064000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * (7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 : Int) = (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 1 * 15789741447491884176494779546309680219377142807615716298968064751934152061577893611251396737172081261879389578024530696056064000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2)))) = N3.frac (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799) (7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G033082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G033082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G033082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1375809412975 : Int) * 549755813888 - (687904706487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375809412974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (687904706487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1375809412974 : Int) = (1 : Int) * 1099511627776 * (687904706487 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) / q11EdgeS004G033082P08LogDown) = N3.frac (1) (1375809412974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1621584145604516069617277269810926470828553784765286056079078013551386072393286894716087373268880024905327413074917905102438600467937224 : Int) * 7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 - (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875) * (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Int) = (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527 : Int) * 7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 * 7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) = N3.frac (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527) (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527 : Int) * 1 + (0 : Int) * 1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000) * (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Int) = (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527 : Int) * 1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogK : Rat) * L2.lo)) = N3.frac (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527) (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1621584145604516069617277269810926470828553784765286056079078013551386072393286894716087373268880024905327413074917905102438600467937224 : Int) * 7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 + (6675999623677862325207344165172543423648000900906277046392914186073810228696707111014344453206813317792361807864108473097776067509237055760323799 : Int) * 7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875) * (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) = (81766675023377144833496854143242481222165480747756108543856122755566955420455416110154188687425436772732651088064655280647734778234577623473301943601623433933 : Int) * 7233527721958431313595697129041002393370926829578324238174748614228758723854531638877418259865594689850316218471969477832317352294921875 * 7894870723745942088247389773154840109688571403807858149484032375967076030788946805625698368586040630939694789012265348028032000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) = N3.frac (81766675023377144833496854143242481222165480747756108543856122755566955420455416110154188687425436772732651088064655280647734778234577623473301943601623433933) (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375809412974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((81766675023377144833496854143242481222165480747756108543856122755566955420455416110154188687425436772732651088064655280647734778234577623473301943601623433933 : Int) * 1375809412974 + (1 : Int) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000) * (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) = (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933 : Int) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 * 1375809412974 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) / q11EdgeS004G033082P08LogDown)) = N3.frac (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933) (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933 : Int) * 1 + (0 : Int) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000) * (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Int) = (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933 : Int) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) / q11EdgeS004G033082P08LogDown)) + ((q11EdgeS004G033082P08LogK : Rat) * L2.hi)) = N3.frac (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933) (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (246484245590 : Int) * 1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 ≤ (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346662369732610417588565216037333948075453778200495161338992400873970628156077140140761632830850760020357009801016007320613224597790041328987870128739243261952 rfl
  have hInt114 : (408833375113801412341345098321966613106517688677055166303061913782401250748310980225113064751838556726281707687503205248005455776601715574177242198246847574527 : Int) * 1099511627776 < ((246484245590 : Int)+1) * 1823715137185312622385147037598768065338059994279615232530811478848394563112246712099536323143375385747069496261833295394475392000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477052767452702204796581821561434117262606216079120071191819077974423934956169571958774690312524625726712486460817288073862167402209958671012129871260756738047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogK : Rat) * L2.lo))) = N3.frac (246484245590) 1099511627776 := root129_rdn_cert (246484245590 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((246484245593 : Int)-1) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 < (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309587043376931344630105243229485801322659532864985222790158982725830061544640068032534710561041230565769604660578664859112527152955846886965529919859623723007 rfl
  have hInt118 : (81766675023642256428167965341649784384495526163202174531527571229793683186054424869464097239535310211273757934345174715686416378234577623473301943601623433933 : Int) * 1099511627776 ≤ (246484245593 : Int) * 364743027437062524477029407519753613067611998855923046506162295769678912622449342419907264628675077149413899252366659078895078400000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55155984060131179846924164290267811744952465990937823716003313043848851077809274387372554067633846583644294591787994219782551247044153113034470080140376276992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) / q11EdgeS004G033082P08LogDown)) + ((q11EdgeS004G033082P08LogK : Rat) * L2.hi))) = N3.frac (246484245593) 1099511627776 := root129_rup_cert (246484245593 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082P08LogPositive.lo = N3.frac (123242122795) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G033082P08LogPositive.hi = N3.frac (246484245593) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (246484245590 : Int) * 549755813888 = (123242122795 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogK : Rat) * L2.lo))) = q11EdgeS004G033082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (246484245593 : Int) * 1099511627776 = (246484245593 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P08LogY * q11EdgeS004G033082P08LogP6) / ((1 : Rat) - (q11EdgeS004G033082P08LogY ^ 2))))) + ((q11EdgeS004G033082P08LogUp - q11EdgeS004G033082P08LogDown) / q11EdgeS004G033082P08LogDown)) + ((q11EdgeS004G033082P08LogK : Rat) * L2.hi))) = q11EdgeS004G033082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082P08LogValue : QI := ⟨((123242122795 : Rat) / 549755813888), ((246484245593 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P08LogValue_exact : logI q11EdgeS004G033082P08LogArgument = q11EdgeS004G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P08LogArgument q11EdgeS004G033082P08LogK q11EdgeS004G033082P08LogPositive q11EdgeS004G033082P08LogValue q11EdgeS004G033082P08LogK_exact q11EdgeS004G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08LogArgument = N3.frac (210287051475961753997562371828465144930561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (210287051475961753997562371828465144930561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210287051475961753997562371828465144930560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P08LogPositive.lo = N3.frac (123242122795) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P08LogPositive.hi = N3.frac (246484245593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082P08LogValue.lo = N3.frac (123242122795) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P08LogValue.hi = N3.frac (246484245593) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123242122795 : Int) * 549755813888 = (123242122795 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P08LogPositive.lo = q11EdgeS004G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (246484245593 : Int) * 1099511627776 = (246484245593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082P08LogPositive.hi = q11EdgeS004G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P08AtanMagnitude : Rat := ((224930598422740520831 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P08AtanReduced : Rat := ((224930598422740520831 : Rat) / 399616412787500000000)
def q11EdgeS004G033082P08AtanRatio : Rat := ((50244784057981041662 : Rat) / 1024163423997740520831)
def q11EdgeS004G033082P08AtanDown : Rat := ((53941317383 : Rat) / 1099511627776)
def q11EdgeS004G033082P08AtanUp : Rat := ((6742664673 : Rat) / 137438953472)
def q11EdgeS004G033082P08AtanIndex : Nat := 2
theorem q11EdgeS004G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P08AtanArgument = q11EdgeS004G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P08AtanArgument = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (224930598422740520831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224930598422740520831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P08AtanMagnitude = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224930598422740520831 : Int) * 399616412787500000000 = (224930598422740520831 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P08AtanArgument = q11EdgeS004G033082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P08AtanMagnitude = q11EdgeS004G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P08AtanMagnitude = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (224930598422740520831 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174685814364759479169 rfl
  have hBridge6 : q11EdgeS004G033082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P08AtanReduced = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224930598422740520831 : Int) * 399616412787500000000 = (224930598422740520831 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082P08AtanMagnitude = q11EdgeS004G033082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P08AtanIndex_exact : atIdx q11EdgeS004G033082P08AtanReduced = q11EdgeS004G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P08AtanReduced = N3.frac (224930598422740520831) (399616412787500000000) := rfl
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
  have hInt12 : (1 : Int) * 399616412787500000000 ≤ (224930598422740520831 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1399828374594424166648 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 399616412787500000000 ≤ (224930598422740520831 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600595549019424166648 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (224930598422740520831 : Int) * 8 < (5 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198637276555575833351 rfl
  have hBridge37 : q11EdgeS004G033082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G033082P08AtanIndex]
theorem q11EdgeS004G033082P08AtanRatio_exact : (q11EdgeS004G033082P08AtanReduced - (q11EdgeS004G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P08AtanReduced * ((q11EdgeS004G033082P08AtanIndex : Rat) / 4)) = q11EdgeS004G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P08AtanReduced = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G033082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((224930598422740520831 : Int) * 2 - (1 : Int) * 399616412787500000000) * (399616412787500000000 : Int) = (25122392028990520831 : Int) * 399616412787500000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G033082P08AtanReduced - ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (25122392028990520831) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224930598422740520831 : Int) * (1 : Int) * (799232825575000000000 : Int) = (224930598422740520831 : Int) * 399616412787500000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G033082P08AtanReduced * ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (224930598422740520831) (799232825575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 799232825575000000000 + (224930598422740520831 : Int) * 1) * (799232825575000000000 : Int) = (1024163423997740520831 : Int) * 1 * 799232825575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P08AtanReduced * ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1024163423997740520831) (799232825575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1024163423997740520831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1024163423997740520831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25122392028990520831 : Int) * 799232825575000000000 * (1024163423997740520831 : Int) = (50244784057981041662 : Int) * 399616412787500000000 * (1024163423997740520831 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P08AtanReduced - ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P08AtanReduced * ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (50244784057981041662) (1024163423997740520831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P08AtanRatio = N3.frac (50244784057981041662) (1024163423997740520831) := rfl
  have hInt35 : (1024163423997740520831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1024163423997740520831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (50244784057981041662 : Int) * 1024163423997740520831 = (50244784057981041662 : Int) * 1024163423997740520831 := rfl
  have hBridge38 : ((q11EdgeS004G033082P08AtanReduced - ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P08AtanReduced * ((q11EdgeS004G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P08AtanDown_exact : rdn q11EdgeS004G033082P08AtanRatio = q11EdgeS004G033082P08AtanDown := by
  have hBridge1 : q11EdgeS004G033082P08AtanRatio = N3.frac (50244784057981041662) (1024163423997740520831) := rfl
  have hInt2 : 0 < (1024163423997740520831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53941317383 : Int) * 1024163423997740520831 ≤ (50244784057981041662 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 922229772908998498439 rfl
  have hInt4 : (50244784057981041662 : Int) * 1099511627776 < ((53941317383 : Int)+1) * 1024163423997740520831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101933651088742022391 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P08AtanRatio) = N3.frac (53941317383) 1099511627776 := root129_rdn_cert (53941317383 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53941317383 : Int) * 1099511627776 = (53941317383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P08AtanRatio) = q11EdgeS004G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P08AtanUp_exact : rup q11EdgeS004G033082P08AtanRatio = q11EdgeS004G033082P08AtanUp := by
  have hBridge1 : q11EdgeS004G033082P08AtanRatio = N3.frac (50244784057981041662) (1024163423997740520831) := rfl
  have hInt2 : 0 < (1024163423997740520831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53941317384 : Int)-1) * 1024163423997740520831 < (50244784057981041662 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922229772908998498438 rfl
  have hInt4 : (50244784057981041662 : Int) * 1099511627776 ≤ (53941317384 : Int) * 1024163423997740520831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101933651088742022392 rfl
  have hBridge5 : (rup q11EdgeS004G033082P08AtanRatio) = N3.frac (53941317384) 1099511627776 := root129_rup_cert (53941317384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P08AtanUp = N3.frac (6742664673) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53941317384 : Int) * 137438953472 = (6742664673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P08AtanRatio) = q11EdgeS004G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P08AtanH0 : Rat := ((8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G033082P08AtanH1 : Rat := ((2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G033082P08AtanH2 : Rat := ((1222323970387080404068840375052445078984218670391220862281596774456969777813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082P08AtanH3 : Rat := ((144418342572222967559612172447056781514718372522719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082P08AtanH4 : Rat := ((13271997024271799080049735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P08AtanP1 : Rat := ((2909665721013537968689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082P08AtanP2 : Rat := ((8466154608041231767852892496134224344378721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082P08AtanP3 : Rat := ((24633679851818377565537686329994062165133211718238341678055866769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082P08AtanP4 : Rat := ((71675773847257782706809204203231046058416110470341106256280292020579129491711477595841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082P08AtanP5 : Rat := ((208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082P08AtanP6 : Rat := ((606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082P08AtanH6_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 6 0 = q11EdgeS004G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P08AtanH5_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 5 1 = q11EdgeS004G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2909665721013537968689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH6)) = q11EdgeS004G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 5 0 q11EdgeS004G033082P08AtanH6 q11EdgeS004G033082P08AtanH5 q11EdgeS004G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5768cb2cb10dcee3 : q11EdgeS004G033082P08AtanH4 = N3.frac (13271997024271799080049735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanH4_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 4 2 = q11EdgeS004G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH4 = N3.frac (13271997024271799080049735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5768cb2cb10dcee3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2909665721013537968689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2909665721013537968689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH5) = N3.frac (-2909665721013537968689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2909665721013537968689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271997024271799080049735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH5)) = N3.frac (13271997024271799080049735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271997024271799080049735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271997024271799080049735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH5)) = q11EdgeS004G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 4 1 q11EdgeS004G033082P08AtanH5 q11EdgeS004G033082P08AtanH4 q11EdgeS004G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e031c4b4c9c943df : q11EdgeS004G033082P08AtanH3 = N3.frac (144418342572222967559612172447056781514718372522719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanH3_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 3 3 = q11EdgeS004G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH3 = N3.frac (144418342572222967559612172447056781514718372522719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e031c4b4c9c943df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH4 = N3.frac (13271997024271799080049735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5768cb2cb10dcee3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2909665721013537968689 : Int) * (13271997024271799080049735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-38617074790917334650375141693605347316992747415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH4) = N3.frac (-38617074790917334650375141693605347316992747415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-38617074790917334650375141693605347316992747415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144418342572222967559612172447056781514718372522719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH4)) = N3.frac (144418342572222967559612172447056781514718372522719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144418342572222967559612172447056781514718372522719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144418342572222967559612172447056781514718372522719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH4)) = q11EdgeS004G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 3 2 q11EdgeS004G033082P08AtanH4 q11EdgeS004G033082P08AtanH3 q11EdgeS004G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a5af3dd7f59b1d2 : q11EdgeS004G033082P08AtanH2 = N3.frac (1222323970387080404068840375052445078984218670391220862281596774456969777813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanH2_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 2 4 = q11EdgeS004G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH2 = N3.frac (1222323970387080404068840375052445078984218670391220862281596774456969777813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a5af3dd7f59b1d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH3 = N3.frac (144418342572222967559612172447056781514718372522719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e031c4b4c9c943df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2909665721013537968689 : Int) * (144418342572222967559612172447056781514718372522719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-420209100867987266476958592479490496845534028716615139335264607763145391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH3) = N3.frac (-420209100867987266476958592479490496845534028716615139335264607763145391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-420209100867987266476958592479490496845534028716615139335264607763145391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222323970387080404068840375052445078984218670391220862281596774456969777813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH3)) = N3.frac (1222323970387080404068840375052445078984218670391220862281596774456969777813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222323970387080404068840375052445078984218670391220862281596774456969777813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222323970387080404068840375052445078984218670391220862281596774456969777813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH3)) = q11EdgeS004G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 2 3 q11EdgeS004G033082P08AtanH3 q11EdgeS004G033082P08AtanH2 q11EdgeS004G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfadc5bc89980462 : q11EdgeS004G033082P08AtanH1 = N3.frac (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanH1_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 1 5 = q11EdgeS004G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH1 = N3.frac (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfadc5bc89980462
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH2 = N3.frac (1222323970387080404068840375052445078984218670391220862281596774456969777813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a5af3dd7f59b1d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2909665721013537968689 : Int) * (1222323970387080404068840375052445078984218670391220862281596774456969777813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3556554156608454736628848221231292452753517583417713486605709543195665190268994300002851680897157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH2) = N3.frac (-3556554156608454736628848221231292452753517583417713486605709543195665190268994300002851680897157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3556554156608454736628848221231292452753517583417713486605709543195665190268994300002851680897157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH2)) = N3.frac (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH2)) = q11EdgeS004G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 1 4 q11EdgeS004G033082P08AtanH2 q11EdgeS004G033082P08AtanH1 q11EdgeS004G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54e52ad100687c05 : q11EdgeS004G033082P08AtanH0 = N3.frac (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanH0_exact : hsum (-q11EdgeS004G033082P08AtanDown ^ 2) 0 6 = q11EdgeS004G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge8 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (-2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P08AtanH0 = N3.frac (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54e52ad100687c05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P08AtanH1 = N3.frac (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfadc5bc89980462
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2909665721013537968689 : Int) * (2463508472332042690429621222404601399913370205738516235802227347491468118086370840976518358730848123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7167986155370972446815201050599233418063589056261630953873447369366288817787092371360612677369112552475023574667588420747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH1) = N3.frac (-7167986155370972446815201050599233418063589056261630953873447369366288817787092371360612677369112552475023574667588420747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7167986155370972446815201050599233418063589056261630953873447369366288817787092371360612677369112552475023574667588420747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH1)) = N3.frac (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P08AtanDown ^ 2)) * q11EdgeS004G033082P08AtanH1)) = q11EdgeS004G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P08AtanDown ^ 2) 0 5 q11EdgeS004G033082P08AtanH1 q11EdgeS004G033082P08AtanH0 q11EdgeS004G033082P08AtanH1_exact hBridge33
theorem q11EdgeS004G033082P08AtanP0_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a14ffd8d8915b1e : q11EdgeS004G033082P08AtanP1 = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP1_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP1 = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a14ffd8d8915b1e
  have hBridge2 : q11EdgeS004G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP0 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2909665721013537968689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2909665721013537968689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP0 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 0 q11EdgeS004G033082P08AtanP0 q11EdgeS004G033082P08AtanP1 q11EdgeS004G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cef86c0348dc5982 : q11EdgeS004G033082P08AtanP2 = N3.frac (8466154608041231767852892496134224344378721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP2_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP2 = N3.frac (8466154608041231767852892496134224344378721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef86c0348dc5982
  have hBridge2 : q11EdgeS004G033082P08AtanP1 = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a14ffd8d8915b1e
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2909665721013537968689 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8466154608041231767852892496134224344378721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP1 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (8466154608041231767852892496134224344378721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8466154608041231767852892496134224344378721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8466154608041231767852892496134224344378721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP1 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 1 q11EdgeS004G033082P08AtanP1 q11EdgeS004G033082P08AtanP2 q11EdgeS004G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7aa1d3b9932c2b78 : q11EdgeS004G033082P08AtanP3 = N3.frac (24633679851818377565537686329994062165133211718238341678055866769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP3_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP3 = N3.frac (24633679851818377565537686329994062165133211718238341678055866769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aa1d3b9932c2b78
  have hBridge2 : q11EdgeS004G033082P08AtanP2 = N3.frac (8466154608041231767852892496134224344378721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cef86c0348dc5982
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8466154608041231767852892496134224344378721 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (24633679851818377565537686329994062165133211718238341678055866769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP2 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (24633679851818377565537686329994062165133211718238341678055866769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24633679851818377565537686329994062165133211718238341678055866769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (24633679851818377565537686329994062165133211718238341678055866769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP2 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 2 q11EdgeS004G033082P08AtanP2 q11EdgeS004G033082P08AtanP3 q11EdgeS004G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1838b7155b540b5b : q11EdgeS004G033082P08AtanP4 = N3.frac (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP4_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP4 = N3.frac (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1838b7155b540b5b
  have hBridge2 : q11EdgeS004G033082P08AtanP3 = N3.frac (24633679851818377565537686329994062165133211718238341678055866769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aa1d3b9932c2b78
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24633679851818377565537686329994062165133211718238341678055866769 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP3 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP3 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 3 q11EdgeS004G033082P08AtanP3 q11EdgeS004G033082P08AtanP4 q11EdgeS004G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8aad9cb6861927d9 : q11EdgeS004G033082P08AtanP5 = N3.frac (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP5_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP5 = N3.frac (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aad9cb6861927d9
  have hBridge2 : q11EdgeS004G033082P08AtanP4 = N3.frac (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1838b7155b540b5b
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71675773847257782706809204203231046058416110470341106256280292020579129491711477595841 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP4 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP4 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 4 q11EdgeS004G033082P08AtanP4 q11EdgeS004G033082P08AtanP5 q11EdgeS004G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76a38e6a567ed968 : q11EdgeS004G033082P08AtanP6 = N3.frac (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanP6_exact : (q11EdgeS004G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P08AtanP6 = N3.frac (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a38e6a567ed968
  have hBridge2 : q11EdgeS004G033082P08AtanP5 = N3.frac (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aad9cb6861927d9
  have hBridge3 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53941317383 : Int) * (53941317383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2909665721013537968689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P08AtanDown ^ 2) = (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanDown) := pow_two q11EdgeS004G033082P08AtanDown
  have hBridge10 : (q11EdgeS004G033082P08AtanDown ^ 2) = N3.frac (2909665721013537968689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208552542190484604574573355688226840832745869283872258219598049619796064253035416781583716335075420454622449 : Int) * (2909665721013537968689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P08AtanP5 * (q11EdgeS004G033082P08AtanDown ^ 2)) = N3.frac (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P08AtanP5 * (q11EdgeS004G033082P08AtanDown ^ 2)) = q11EdgeS004G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P08AtanDown ^ 2) 5 q11EdgeS004G033082P08AtanP5 q11EdgeS004G033082P08AtanP6 q11EdgeS004G033082P08AtanP5_exact hBridge19
def q11EdgeS004G033082P08AtanSeries : QI := ⟨((7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977 : Rat) / (45045 * 2 ^ 520)), ((7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G033082P08AtanShifted : QI := ⟨((7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G033082P08AtanPositive : QI := ⟨((7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G033082P08AtanValue : QI := ⟨((35230252587 : Rat) / 68719476736), ((281842020697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bfdd2bbb7a217492 : q11EdgeS004G033082P08AtanSeries.lo = N3.frac (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d3f0a6e0815084 : q11EdgeS004G033082P08AtanSeries.hi = N3.frac (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanSeries_exact : atser q11EdgeS004G033082P08AtanRatio = q11EdgeS004G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P08AtanRatio q11EdgeS004G033082P08AtanDown q11EdgeS004G033082P08AtanUp q11EdgeS004G033082P08AtanH0 q11EdgeS004G033082P08AtanP6 q11EdgeS004G033082P08AtanSeries
    q11EdgeS004G033082P08AtanDown_exact q11EdgeS004G033082P08AtanUp_exact q11EdgeS004G033082P08AtanH0_exact q11EdgeS004G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08AtanDown = N3.frac (53941317383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P08AtanUp = N3.frac (6742664673) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G033082P08AtanH0 = N3.frac (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54e52ad100687c05
  have hBridge7 : q11EdgeS004G033082P08AtanP6 = N3.frac (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a38e6a567ed968
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53941317383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53941317383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (53941317383 : Int) * (8940327841415767290710944729939836911134366983096997841004361223043977721470567647020360536438308473372929467310902476127093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (482253061601879195488709097389455965318757255994031356816082020219393255640625062941096781959106933761867392916690514000932104158157619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) = N3.frac (482253061601879195488709097389455965318757255994031356816082020219393255640625062941096781959106933761867392916690514000932104158157619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53941317383 : Int) * (606818183041882684095062013296441122298004625176753028148684084861630332449688889880745309157553846350053684726938917859878499361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) = N3.frac (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat)) = N3.frac (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((482253061601879195488709097389455965318757255994031356816082020219393255640625062941096781959106933761867392916690514000932104158157619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) - ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat))) = N3.frac (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((482253061601879195488709097389455965318757255994031356816082020219393255640625062941096781959106933761867392916690514000932104158157619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32732572205237582244623666202290296642249385794261187564774501135322107401488472288666219741856068377880661926944431858334273255849463692263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7579106310863308888181162094144226811414007797685358459751181184883289120953550403113238007371826360076814610339226712669707440465525727888025284597373363505567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) + ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat))) = N3.frac (7579106310863308888181162094144226811414007797685358459751181184883289120953550403113238007371826360076814610339226712669707440465525727888025284597373363505567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6742664673 : Int) * 1099511627776 - (53941317383 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G033082P08AtanUp - q11EdgeS004G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7579106310863308888181162094144226811414007797685358459751181184883289120953550403113238007371826360076814610339226712669707440465525727888025284597373363505567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) + ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P08AtanUp - q11EdgeS004G033082P08AtanDown)) = N3.frac (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P08AtanSeries.lo = N3.frac (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfdd2bbb7a217492
  have hBridge52 : q11EdgeS004G033082P08AtanSeries.hi = N3.frac (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d3f0a6e0815084
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) - ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat))) = q11EdgeS004G033082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanH0) + ((q11EdgeS004G033082P08AtanDown * q11EdgeS004G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P08AtanUp - q11EdgeS004G033082P08AtanDown)) = q11EdgeS004G033082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_67321c65e9203f33 : q11EdgeS004G033082P08AtanShifted.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c828349269bec006 : q11EdgeS004G033082P08AtanShifted.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanShifted_exact : atanS q11EdgeS004G033082P08AtanReduced = q11EdgeS004G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P08AtanReduced q11EdgeS004G033082P08AtanRatio q11EdgeS004G033082P08AtanIndex q11EdgeS004G033082P08AtanSeries q11EdgeS004G033082P08AtanShifted
    q11EdgeS004G033082P08AtanIndex_exact q11EdgeS004G033082P08AtanRatio_exact q11EdgeS004G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P08AtanSeries.lo = N3.frac (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfdd2bbb7a217492
  have hBridge9 : q11EdgeS004G033082P08AtanSeries.hi = N3.frac (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3d3f0a6e0815084
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7579106310863308661344436711847781856172001015813602728962937630653259297066257535331033715056713399619911799276672853956720286740612949631511621560589976122977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G033082P08AtanSeries.lo) = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7579106311003928051630145964206810858630040973927804063087524810373739846199875273088374349730145548489309606180121116782071201793851181952498825408995204483487 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G033082P08AtanSeries.hi) = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P08AtanShifted.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67321c65e9203f33
  have hBridge21 : q11EdgeS004G033082P08AtanShifted.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c828349269bec006
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G033082P08AtanSeries.lo) = q11EdgeS004G033082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G033082P08AtanSeries.hi) = q11EdgeS004G033082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_56725e1867c1ff9f : q11EdgeS004G033082P08AtanPositive.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9de1a67f5045e4c : q11EdgeS004G033082P08AtanPositive.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P08AtanPositive_exact : atanP q11EdgeS004G033082P08AtanMagnitude = q11EdgeS004G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P08AtanMagnitude q11EdgeS004G033082P08AtanReduced q11EdgeS004G033082P08AtanShifted q11EdgeS004G033082P08AtanPositive
    q11EdgeS004G033082P08AtanReduced_exact q11EdgeS004G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08AtanMagnitude = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hInt5 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (224930598422740520831 : Int) * 1 ≤ (1 : Int) * 399616412787500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174685814364759479169 rfl
  have hBridge8 : q11EdgeS004G033082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P08AtanShifted.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67321c65e9203f33
  have hBridge10 : q11EdgeS004G033082P08AtanShifted.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c828349269bec006
  have hBridge11 : q11EdgeS004G033082P08AtanPositive.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56725e1867c1ff9f
  have hBridge12 : q11EdgeS004G033082P08AtanPositive.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de1a67f5045e4c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G033082P08AtanShifted.lo = q11EdgeS004G033082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G033082P08AtanShifted.hi = q11EdgeS004G033082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G033082P08AtanValue_exact : atanI q11EdgeS004G033082P08AtanArgument = q11EdgeS004G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P08AtanArgument q11EdgeS004G033082P08AtanMagnitude q11EdgeS004G033082P08AtanPositive q11EdgeS004G033082P08AtanValue
    q11EdgeS004G033082P08AtanMagnitude_exact q11EdgeS004G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08AtanArgument = N3.frac (224930598422740520831) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (224930598422740520831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224930598422740520831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P08AtanPositive.lo = N3.frac (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56725e1867c1ff9f
  have hBridge10 : q11EdgeS004G033082P08AtanPositive.hi = N3.frac (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9de1a67f5045e4c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (563684041392 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12757064521656849847869142646127464779721909755386123192402522342960224845807332234025072788849150591510914744170186719897787600180649614588710681238134943524392176848667148288 rfl
  have hInt13 : (7559278330822667898232306567256390697699015358979986204540635018575775685056102787229429945035310213561999821982853966148990194335078950967005488543617100708620391931185069713 : Int) * 1099511627776 < ((563684041392 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1987923471611321205605270343232455601437954341014862151824963624628809840097524298446617342032884684375254324482407619963231531930291138420007671288209248475607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P08AtanPositive.lo) = N3.frac (563684041392) 1099511627776 := root129_rdn_cert (563684041392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((563684041394 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2551417664684750208914542334001554335362985539742058207989216876649261648006122988318807048147315561845548666475712696776431527031369999078421532081223042566031576263406125055 rfl
  have hInt17 : (1511855666167215681667494059912370528832781736553945391788187925122243572093021104874338424138545232434524601168921979467892885043669706742056193454251237800544778050394626531 : Int) * 1099511627776 ≤ (563684041394 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 397579933968884001780340263870429740868987279538138860856280316868545289174848318175530978029091493331685147254806171195772299390818151523322138424045795833968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS004G033082P08AtanPositive.hi) = N3.frac (563684041394) 1099511627776 := root129_rup_cert (563684041394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P08AtanValue.lo = N3.frac (35230252587) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G033082P08AtanValue.hi = N3.frac (281842020697) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (563684041392 : Int) * 68719476736 = (35230252587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P08AtanPositive.lo) = q11EdgeS004G033082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (563684041394 : Int) * 549755813888 = (281842020697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P08AtanPositive.hi) = q11EdgeS004G033082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P08 : EV := ⟨⟨((3454421761 : Rat) / 274877906944), ((1727210881 : Rat) / 137438953472)⟩, ⟨((123242122795 : Rat) / 1099511627776), ((246484245593 : Rat) / 2199023255552)⟩, ⟨((35230252587 : Rat) / 68719476736), ((281842020697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G033082P08AtU_exact : edge q11EdgeS004G033082P08U q11EdgeS004G033082Y = q11EdgeS004G033082P08 := by
  refine q11Edge082_exact q11EdgeS004G033082P08U q11EdgeS004G033082Y q11EdgeS004G033082P08LogArgument q11EdgeS004G033082P08AtanArgument q11EdgeS004G033082P08LogValue q11EdgeS004G033082P08AtanValue q11EdgeS004G033082P08
    q11EdgeS004G033082P08LogArgument_exact q11EdgeS004G033082P08AtanArgument_exact q11EdgeS004G033082P08LogValue_exact q11EdgeS004G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P08U = N3.frac (224930598422740520831) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (224930598422740520831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224930598422740520831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P08LogValue.lo = N3.frac (123242122795) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P08LogValue.hi = N3.frac (246484245593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (123242122795 : Int) * (1099511627776 : Int) = (123242122795 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) = N3.frac (123242122795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (246484245593 : Int) * (2199023255552 : Int) = (246484245593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) = N3.frac (246484245593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P08AtanValue.lo = N3.frac (35230252587) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G033082P08AtanValue.hi = N3.frac (281842020697) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((123242122795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976269504981 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-976269504981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224930598422740520831 : Int) * (-976269504981 : Int) * (450740796106178254368113950720000 : Int) = (-219592883977248987645090488759211 : Int) * 409946365931480845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (-219592883977248987645090488759211) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (176070623478975880612544512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (35230252587 : Int) * (176070623478975880612544512 : Int) = (87991169752590510976640625 : Int) * 81989273186296169 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.lo) = N3.frac (87991169752590510976640625) (176070623478975880612544512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (176070623478975880612544512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-219592883977248987645090488759211 : Int) * 176070623478975880612544512 + (87991169752590510976640625 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (5664510589382720455109511240789 : Int) * 450740796106178254368113950720000 * 176070623478975880612544512 := rfl
  have hBridge57 : ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.lo)) = N3.frac (5664510589382720455109511240789) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((246484245593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952539009959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1952539009959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (224930598422740520831 : Int) * (-1952539009959 : Int) * (901481592212356508736227901440000 : Int) = (-439185767953823183494912755955929 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (-439185767953823183494912755955929) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (281842020697 : Int) * (1408564987831807044900356096 : Int) = (703929358023221690393046875 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.hi) = N3.frac (703929358023221690393046875) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-439185767953823183494912755955929 : Int) * 1408564987831807044900356096 + (703929358023221690393046875 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (11329021181038698356637244044071 : Int) * 901481592212356508736227901440000 * 1408564987831807044900356096 := rfl
  have hBridge77 : ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.hi)) = N3.frac (11329021181038698356637244044071) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (13817687044 : Int) * 450740796106178254368113950720000 ≤ (5664510589382720455109511240789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127999196907805697120284404875264 rfl
  have hInt80 : (5664510589382720455109511240789 : Int) * 1099511627776 < ((13817687044 : Int)+1) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322741599198372557247829545844735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.lo))) = N3.frac (13817687044) 1099511627776 := root129_rdn_cert (13817687044 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((13817687048 : Int)-1) * 901481592212356508736227901440000 < (11329021181038698356637244044071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51026612443753759075585644036095 rfl
  have hInt84 : (11329021181038698356637244044071 : Int) * 1099511627776 ≤ (13817687048 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 850454979768602749660642257403904 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.hi))) = N3.frac (13817687048) 1099511627776 := root129_rup_cert (13817687048 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P08.g.lo = N3.frac (3454421761) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13817687044 : Int) * 274877906944 = (3454421761 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.lo))) = q11EdgeS004G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P08.g.hi = N3.frac (1727210881) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13817687048 : Int) * 137438953472 = (1727210881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P08AtanValue.hi))) = q11EdgeS004G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P08.l.lo = N3.frac (123242122795) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (123242122795 : Int) * 1099511627776 = (123242122795 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.lo) = q11EdgeS004G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P08.l.hi = N3.frac (246484245593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (246484245593 : Int) * 2199023255552 = (246484245593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P08LogValue.hi) = q11EdgeS004G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P08.a.lo = N3.frac (35230252587) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35230252587 : Int) * 68719476736 = (35230252587 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G033082P08AtanValue.lo = q11EdgeS004G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P08.a.hi = N3.frac (281842020697) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (281842020697 : Int) * 549755813888 = (281842020697 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G033082P08AtanValue.hi = q11EdgeS004G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P08_exact : edge (q11EdgeS004G033082X - pinnedEdge 8) q11EdgeS004G033082Y = q11EdgeS004G033082P08 := by
  rw [q11EdgeS004G033082P08U_exact]
  exact q11EdgeS004G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
