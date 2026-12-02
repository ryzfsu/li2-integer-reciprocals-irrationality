/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P02U : Rat := ((2379657291953799825349 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082P02LogArgument : Rat := ((5696469025674496405152908045953782902971801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082P02AtanArgument : Rat := ((2379657291953799825349 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082P02U_exact : q11EdgeS002G003082X - pinnedEdge 2 = q11EdgeS002G003082P02U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (16 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (2379657291953799825349 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 2) = N3.frac (2379657291953799825349) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P02U = N3.frac (2379657291953799825349) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2379657291953799825349 : Int) * 1255141045903107005000 = (2379657291953799825349 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 2) = q11EdgeS002G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P02LogArgument_exact : q11EdgeS002G003082P02U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P02LogArgument := by
  have hBridge1 : q11EdgeS002G003082P02U = N3.frac (2379657291953799825349) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379657291953799825349 : Int) * (2379657291953799825349 : Int) * (1575379045110745365820642712480070025000000 : Int) = (5662768827148892099002283045953782902971801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082P02U * q11EdgeS002G003082P02U) = N3.frac (5662768827148892099002283045953782902971801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02U ^ 2) = (q11EdgeS002G003082P02U * q11EdgeS002G003082P02U) := pow_two q11EdgeS002G003082P02U
  have hBridge8 : (q11EdgeS002G003082P02U ^ 2) = N3.frac (5662768827148892099002283045953782902971801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5662768827148892099002283045953782902971801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P02U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P02LogArgument = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 = (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P02U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P02AtanArgument_exact : q11EdgeS002G003082P02U / q11EdgeS002G003082Y = q11EdgeS002G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P02U = N3.frac (2379657291953799825349) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2379657291953799825349 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (2379657291953799825349 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P02U / q11EdgeS002G003082Y) = N3.frac (2379657291953799825349) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P02AtanArgument = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2379657291953799825349 : Int) * 183576138225000000000 = (2379657291953799825349 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P02U / q11EdgeS002G003082Y) = q11EdgeS002G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P02LogK : Int := 2
def q11EdgeS002G003082P02LogDown : Rat := ((993940783717 : Rat) / 1099511627776)
def q11EdgeS002G003082P02LogUp : Rat := ((496970391859 : Rat) / 549755813888)
def q11EdgeS002G003082P02LogY : Rat := ((-105570844059 : Rat) / 2093452411493)
theorem q11EdgeS002G003082P02LogK_exact : logRed q11EdgeS002G003082P02LogArgument = q11EdgeS002G003082P02LogK := by
  have hBridge1 : q11EdgeS002G003082P02LogArgument = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (390664518225076678530242667613460435268201 : Int) * 5696469025674496405152908045953782902971801 + (-1412617702644862986873673688077112474924135 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P02LogArgument.num = (5696469025674496405152908045953782902971801 : Int) ∧ q11EdgeS002G003082P02LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (390664518225076678530242667613460435268201) (-1412617702644862986873673688077112474924135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5696469025674496405152908045953782902971801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5696469025674496405152908045953782902971801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5696469025674496405152908045953782902971801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5696469025674496405152908045953782902971801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P02LogArgument / pow2z (2 : Int)) = N3.frac (5696469025674496405152908045953782902971801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6301516180442981463282570849920280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301516180442981463282570849920280099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5696469025674496405152908045953782902971801 : Int) * 3 ≤ (4 : Int) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8116657644748436637671559261819771691084597 rfl
  have hBridge42 : (q11EdgeS002G003082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6301516180442981463282570849920280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301516180442981463282570849920280099999999 rfl
  have hInt45 : (2 : Int) * 6301516180442981463282570849920280100000000 ≤ (5696469025674496405152908045953782902971801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4486374716137526288893582438020788508915403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5696469025674496405152908045953782902971801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G003082P02LogDown_exact : rdn (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK) = q11EdgeS002G003082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogArgument = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5696469025674496405152908045953782902971801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK) = N3.frac (5696469025674496405152908045953782902971801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993940783717 : Int) * 6301516180442981463282570849920280100000000 ≤ (5696469025674496405152908045953782902971801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76894911552389790349260545284453636344576 rfl
  have hInt18 : (5696469025674496405152908045953782902971801 : Int) * 1099511627776 < ((993940783717 : Int)+1) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6224621268890591672933310304635826463655423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK)) = N3.frac (993940783717) 1099511627776 := root129_rdn_cert (993940783717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P02LogDown = N3.frac (993940783717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993940783717 : Int) * 1099511627776 = (993940783717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK)) = q11EdgeS002G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P02LogUp_exact : rup (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK) = q11EdgeS002G003082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogArgument = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5696469025674496405152908045953782902971801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (5696469025674496405152908045953782902971801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK) = N3.frac (5696469025674496405152908045953782902971801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993940783718 : Int)-1) * 6301516180442981463282570849920280100000000 < (5696469025674496405152908045953782902971801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76894911552389790349260545284453636344575 rfl
  have hInt18 : (5696469025674496405152908045953782902971801 : Int) * 1099511627776 ≤ (993940783718 : Int) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6224621268890591672933310304635826463655424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK)) = N3.frac (993940783718) 1099511627776 := root129_rup_cert (993940783718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P02LogUp = N3.frac (496970391859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993940783718 : Int) * 549755813888 = (496970391859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P02LogArgument / pow2z q11EdgeS002G003082P02LogK)) = q11EdgeS002G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P02LogY_exact : logCoordinate q11EdgeS002G003082P02LogDown = q11EdgeS002G003082P02LogY := by
  have hBridge1 : q11EdgeS002G003082P02LogDown = N3.frac (993940783717) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((993940783717 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105570844059 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P02LogDown - (1 : Rat)) = N3.frac (-105570844059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((993940783717 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093452411493 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P02LogDown + (1 : Rat)) = N3.frac (2093452411493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105570844059 : Int) * 1099511627776 * (2093452411493 : Int) = (-105570844059 : Int) * 1099511627776 * (2093452411493 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P02LogDown - (1 : Rat)) / (q11EdgeS002G003082P02LogDown + (1 : Rat))) = N3.frac (-105570844059) (2093452411493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P02LogDown = ((q11EdgeS002G003082P02LogDown - (1 : Rat)) / (q11EdgeS002G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P02LogDown = N3.frac (-105570844059) (2093452411493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt23 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105570844059 : Int) * 2093452411493 = (-105570844059 : Int) * 2093452411493 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P02LogDown = q11EdgeS002G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P02LogH0 : Rat := ((622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988 : Rat) / 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865)
def q11EdgeS002G003082P02LogH1 : Rat := ((142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849 : Rat) / 426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155)
def q11EdgeS002G003082P02LogH2 : Rat := ((6493203601310758754424913489605300568744743807105250163928590874519856324448 : Rat) / 32407034171639087351536645485725972640057714057494760086434810952942803089865)
def q11EdgeS002G003082P02LogH3 : Rat := ((211692274440748297931437807240309371272646243722695 : Rat) / 1478914601757898426361333429499491047894710915178877)
def q11EdgeS002G003082P02LogH4 : Rat := ((48308279819082394243738868 : Rat) / 433871756919399842850415851)
def q11EdgeS002G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P02LogP1 : Rat := ((11145203115329695595481 : Rat) / 4382542999185856998489049)
def q11EdgeS002G003082P02LogP2 : Rat := ((124215552481954751980621941432309571187621361 : Rat) / 19206683139712966576121213370123260362268972924401)
def q11EdgeS002G003082P02LogP3 : Rat := ((1384407562494281403607019560749873009597851452183578099990850669641 : Rat) / 84174114731530097016978299962924604259890166383103272951778729747903384649)
def q11EdgeS002G003082P02LogP4 : Rat := ((15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321 : Rat) / 368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801)
def q11EdgeS002G003082P02LogP5 : Rat := ((171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401 : Rat) / 1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249)
def q11EdgeS002G003082P02LogP6 : Rat := ((1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881 : Rat) / 7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201)
theorem q11EdgeS002G003082P02LogH6_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 6 0 = q11EdgeS002G003082P02LogH6 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P02LogH5_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 5 1 = q11EdgeS002G003082P02LogH5 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4382542999185856998489049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH6)) = q11EdgeS002G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 5 0 q11EdgeS002G003082P02LogH6 q11EdgeS002G003082P02LogH5 q11EdgeS002G003082P02LogH6_exact hBridge32
theorem q11EdgeS002G003082P02LogH4_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 4 2 = q11EdgeS002G003082P02LogH4 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH4 = N3.frac (48308279819082394243738868) (433871756919399842850415851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48207972991044426983379539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (1 : Int) * (48207972991044426983379539 : Int) = (11145203115329695595481 : Int) * 4382542999185856998489049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH5) = N3.frac (11145203115329695595481) (48207972991044426983379539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48207972991044426983379539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433871756919399842850415851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48207972991044426983379539 + (11145203115329695595481 : Int) * 9) * (433871756919399842850415851 : Int) = (48308279819082394243738868 : Int) * 9 * 48207972991044426983379539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH5)) = N3.frac (48308279819082394243738868) (433871756919399842850415851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433871756919399842850415851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433871756919399842850415851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48308279819082394243738868 : Int) * 433871756919399842850415851 = (48308279819082394243738868 : Int) * 433871756919399842850415851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH5)) = q11EdgeS002G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 4 1 q11EdgeS002G003082P02LogH5 q11EdgeS002G003082P02LogH4 q11EdgeS002G003082P02LogH5_exact hBridge32
theorem q11EdgeS002G003082P02LogH3_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 3 3 = q11EdgeS002G003082P02LogH3 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH3 = N3.frac (211692274440748297931437807240309371272646243722695) (1478914601757898426361333429499491047894710915178877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH4 = N3.frac (48308279819082394243738868) (433871756919399842850415851) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433871756919399842850415851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211273514536842632337333347071355863984958702168411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (48308279819082394243738868 : Int) * (211273514536842632337333347071355863984958702168411 : Int) = (59822843415095084872065738421929612526791650612 : Int) * 4382542999185856998489049 * 433871756919399842850415851 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH4) = N3.frac (59822843415095084872065738421929612526791650612) (211273514536842632337333347071355863984958702168411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211273514536842632337333347071355863984958702168411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1478914601757898426361333429499491047894710915178877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211273514536842632337333347071355863984958702168411 + (59822843415095084872065738421929612526791650612 : Int) * 7) * (1478914601757898426361333429499491047894710915178877 : Int) = (211692274440748297931437807240309371272646243722695 : Int) * 7 * 211273514536842632337333347071355863984958702168411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH4)) = N3.frac (211692274440748297931437807240309371272646243722695) (1478914601757898426361333429499491047894710915178877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1478914601757898426361333429499491047894710915178877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1478914601757898426361333429499491047894710915178877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211692274440748297931437807240309371272646243722695 : Int) * 1478914601757898426361333429499491047894710915178877 = (211692274440748297931437807240309371272646243722695 : Int) * 1478914601757898426361333429499491047894710915178877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH4)) = q11EdgeS002G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 3 2 q11EdgeS002G003082P02LogH4 q11EdgeS002G003082P02LogH3 q11EdgeS002G003082P02LogH4_exact hBridge32
theorem q11EdgeS002G003082P02LogH2_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 2 4 = q11EdgeS002G003082P02LogH2 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH2 = N3.frac (6493203601310758754424913489605300568744743807105250163928590874519856324448) (32407034171639087351536645485725972640057714057494760086434810952942803089865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH3 = N3.frac (211692274440748297931437807240309371272646243722695) (1478914601757898426361333429499491047894710915178877) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1478914601757898426361333429499491047894710915178877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6481406834327817470307329097145194528011542811498952017286962190588560617973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (211692274440748297931437807240309371272646243722695 : Int) * (6481406834327817470307329097145194528011542811498952017286962190588560617973 : Int) = (2359353396588256823516878492021208146640199121259629328325736786259141295 : Int) * 4382542999185856998489049 * 1478914601757898426361333429499491047894710915178877 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH3) = N3.frac (2359353396588256823516878492021208146640199121259629328325736786259141295) (6481406834327817470307329097145194528011542811498952017286962190588560617973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6481406834327817470307329097145194528011542811498952017286962190588560617973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32407034171639087351536645485725972640057714057494760086434810952942803089865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6481406834327817470307329097145194528011542811498952017286962190588560617973 + (2359353396588256823516878492021208146640199121259629328325736786259141295 : Int) * 5) * (32407034171639087351536645485725972640057714057494760086434810952942803089865 : Int) = (6493203601310758754424913489605300568744743807105250163928590874519856324448 : Int) * 5 * 6481406834327817470307329097145194528011542811498952017286962190588560617973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH3)) = N3.frac (6493203601310758754424913489605300568744743807105250163928590874519856324448) (32407034171639087351536645485725972640057714057494760086434810952942803089865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32407034171639087351536645485725972640057714057494760086434810952942803089865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32407034171639087351536645485725972640057714057494760086434810952942803089865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6493203601310758754424913489605300568744743807105250163928590874519856324448 : Int) * 32407034171639087351536645485725972640057714057494760086434810952942803089865 = (6493203601310758754424913489605300568744743807105250163928590874519856324448 : Int) * 32407034171639087351536645485725972640057714057494760086434810952942803089865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH3)) = q11EdgeS002G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 2 3 q11EdgeS002G003082P02LogH3 q11EdgeS002G003082P02LogH2 q11EdgeS002G003082P02LogH3_exact hBridge32
theorem q11EdgeS002G003082P02LogH1_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 1 5 = q11EdgeS002G003082P02LogH1 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH1 = N3.frac (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849) (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH2 = N3.frac (6493203601310758754424913489605300568744743807105250163928590874519856324448) (32407034171639087351536645485725972640057714057494760086434810952942803089865) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32407034171639087351536645485725972640057714057494760086434810952942803089865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (6493203601310758754424913489605300568744743807105250163928590874519856324448 : Int) * (142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385 : Int) = (72368073005798667180743590177626571715942519593492679546043544103897186471326346836367447298619488 : Int) * 4382542999185856998489049 * 32407034171639087351536645485725972640057714057494760086434810952942803089865 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH2) = N3.frac (72368073005798667180743590177626571715942519593492679546043544103897186471326346836367447298619488) (142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385 + (72368073005798667180743590177626571715942519593492679546043544103897186471326346836367447298619488 : Int) * 3) * (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 : Int) = (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849 : Int) * 3 * 142025220733293720728299262734635611473299407762277606771105476124206749540845750114848158033565388385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH2)) = N3.frac (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849) (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849 : Int) * 426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 = (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849 : Int) * 426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH2)) = q11EdgeS002G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 1 4 q11EdgeS002G003082P02LogH2 q11EdgeS002G003082P02LogH1 q11EdgeS002G003082P02LogH2_exact hBridge32
theorem q11EdgeS002G003082P02LogH0_exact : hsum (q11EdgeS002G003082P02LogY ^ 2) 0 6 = q11EdgeS002G003082P02LogH0 := by
  have hBridge1 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt2 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge6 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge8 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P02LogH0 = N3.frac (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988) (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P02LogH1 = N3.frac (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849) (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155) := rfl
  have hInt19 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11145203115329695595481 : Int) * (142242324952311116729841493505168491188447235321058084809743606756518441100259729155357260375461246849 : Int) * (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) = (528439867730078917551437381809159109732420366255669334851471003288140731775360601036084004500698682354681065351639929963123 : Int) * 4382542999185856998489049 * 426075662199881162184897788203906834419898223286832820313316428372620248622537250344544474100696165155 := rfl
  have hBridge23 : ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH1) = N3.frac (528439867730078917551437381809159109732420366255669334851471003288140731775360601036084004500698682354681065351639929963123) (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 + (528439867730078917551437381809159109732420366255669334851471003288140731775360601036084004500698682354681065351639929963123 : Int) * 1) * (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) = (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988 : Int) * 1 * 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH1)) = N3.frac (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988) (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988 : Int) * 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 = (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988 : Int) * 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P02LogY ^ 2) * q11EdgeS002G003082P02LogH1)) = q11EdgeS002G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 0 5 q11EdgeS002G003082P02LogH1 q11EdgeS002G003082P02LogH0 q11EdgeS002G003082P02LogH1_exact hBridge32
theorem q11EdgeS002G003082P02LogP0_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P02LogP0 := by
  have hBridge1 : q11EdgeS002G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P02LogP1_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P02LogP1 := by
  have hBridge1 : q11EdgeS002G003082P02LogP1 = N3.frac (11145203115329695595481) (4382542999185856998489049) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11145203115329695595481 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 1 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP0 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11145203115329695595481 : Int) * 4382542999185856998489049 = (11145203115329695595481 : Int) * 4382542999185856998489049 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP0 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 0 q11EdgeS002G003082P02LogP0 q11EdgeS002G003082P02LogP1 q11EdgeS002G003082P02LogP0_exact hBridge19
theorem q11EdgeS002G003082P02LogP2_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P02LogP2 := by
  have hBridge1 : q11EdgeS002G003082P02LogP2 = N3.frac (124215552481954751980621941432309571187621361) (19206683139712966576121213370123260362268972924401) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP1 = N3.frac (11145203115329695595481) (4382542999185856998489049) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19206683139712966576121213370123260362268972924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11145203115329695595481 : Int) * (11145203115329695595481 : Int) * (19206683139712966576121213370123260362268972924401 : Int) = (124215552481954751980621941432309571187621361 : Int) * 4382542999185856998489049 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP1 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (124215552481954751980621941432309571187621361) (19206683139712966576121213370123260362268972924401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19206683139712966576121213370123260362268972924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19206683139712966576121213370123260362268972924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124215552481954751980621941432309571187621361 : Int) * 19206683139712966576121213370123260362268972924401 = (124215552481954751980621941432309571187621361 : Int) * 19206683139712966576121213370123260362268972924401 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP1 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 1 q11EdgeS002G003082P02LogP1 q11EdgeS002G003082P02LogP2 q11EdgeS002G003082P02LogP1_exact hBridge19
theorem q11EdgeS002G003082P02LogP3_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P02LogP3 := by
  have hBridge1 : q11EdgeS002G003082P02LogP3 = N3.frac (1384407562494281403607019560749873009597851452183578099990850669641) (84174114731530097016978299962924604259890166383103272951778729747903384649) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP2 = N3.frac (124215552481954751980621941432309571187621361) (19206683139712966576121213370123260362268972924401) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (19206683139712966576121213370123260362268972924401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84174114731530097016978299962924604259890166383103272951778729747903384649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124215552481954751980621941432309571187621361 : Int) * (11145203115329695595481 : Int) * (84174114731530097016978299962924604259890166383103272951778729747903384649 : Int) = (1384407562494281403607019560749873009597851452183578099990850669641 : Int) * 19206683139712966576121213370123260362268972924401 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP2 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (1384407562494281403607019560749873009597851452183578099990850669641) (84174114731530097016978299962924604259890166383103272951778729747903384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84174114731530097016978299962924604259890166383103272951778729747903384649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84174114731530097016978299962924604259890166383103272951778729747903384649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1384407562494281403607019560749873009597851452183578099990850669641 : Int) * 84174114731530097016978299962924604259890166383103272951778729747903384649 = (1384407562494281403607019560749873009597851452183578099990850669641 : Int) * 84174114731530097016978299962924604259890166383103272951778729747903384649 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP2 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 2 q11EdgeS002G003082P02LogP2 q11EdgeS002G003082P02LogP3 q11EdgeS002G003082P02LogP2_exact hBridge19
theorem q11EdgeS002G003082P02LogP4_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P02LogP4 := by
  have hBridge1 : q11EdgeS002G003082P02LogP4 = N3.frac (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321) (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP3 = N3.frac (1384407562494281403607019560749873009597851452183578099990850669641) (84174114731530097016978299962924604259890166383103272951778729747903384649) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (84174114731530097016978299962924604259890166383103272951778729747903384649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1384407562494281403607019560749873009597851452183578099990850669641 : Int) * (11145203115329695595481 : Int) * (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 : Int) = (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321 : Int) * 84174114731530097016978299962924604259890166383103272951778729747903384649 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP3 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321) (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321 : Int) * 368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 = (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321 : Int) * 368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP3 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 3 q11EdgeS002G003082P02LogP3 q11EdgeS002G003082P02LogP4 q11EdgeS002G003082P02LogP3_exact hBridge19
theorem q11EdgeS002G003082P02LogP5_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P02LogP5 := by
  have hBridge1 : q11EdgeS002G003082P02LogP5 = N3.frac (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401) (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP4 = N3.frac (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321) (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15429503478397255344872478473354817217817443338978181454729655734188463203894037103492321 : Int) * (11145203115329695595481 : Int) * (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 : Int) = (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401 : Int) * 368896677229334339554024059051001588242336124057863913691183054868069479326872078220384826061208801 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP4 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401) (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401 : Int) * 1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 = (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401 : Int) * 1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP4 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 4 q11EdgeS002G003082P02LogP4 q11EdgeS002G003082P02LogP5 q11EdgeS002G003082P02LogP4_exact hBridge19
theorem q11EdgeS002G003082P02LogP6_exact : (q11EdgeS002G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P02LogP6 := by
  have hBridge1 : q11EdgeS002G003082P02LogP6 = N3.frac (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881) (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201) := rfl
  have hBridge2 : q11EdgeS002G003082P02LogP5 = N3.frac (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401) (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249) := rfl
  have hBridge3 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hInt4 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge8 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge10 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge9.trans hBridge8
  have hInt11 : (1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171964950235423464814409490279408295166555673257343862531081579044338436788256094082056295068640924196805801401 : Int) * (11145203115329695595481 : Int) * (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 : Int) = (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881 : Int) * 1616705550214343956425204511261681894348880692033372930094710949565039436042566520256617914523772745457823609805447500920249 * 4382542999185856998489049 := rfl
  have hBridge15 : (q11EdgeS002G003082P02LogP5 * (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881) (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881 : Int) * 7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 = (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881 : Int) * 7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 := rfl
  have hBridge19 : (q11EdgeS002G003082P02LogP5 * (q11EdgeS002G003082P02LogY ^ 2)) = q11EdgeS002G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02LogY ^ 2) 5 q11EdgeS002G003082P02LogP5 q11EdgeS002G003082P02LogP6 q11EdgeS002G003082P02LogP5_exact hBridge19
def q11EdgeS002G003082P02LogPositive : QI := ⟨((1413257937973 : Rat) / 1099511627776), ((1413257937975 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P02LogPositive_exact : logPos q11EdgeS002G003082P02LogArgument q11EdgeS002G003082P02LogK = q11EdgeS002G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P02LogArgument q11EdgeS002G003082P02LogK q11EdgeS002G003082P02LogDown q11EdgeS002G003082P02LogUp q11EdgeS002G003082P02LogY q11EdgeS002G003082P02LogH0 q11EdgeS002G003082P02LogP6 q11EdgeS002G003082P02LogPositive
    q11EdgeS002G003082P02LogDown_exact q11EdgeS002G003082P02LogUp_exact q11EdgeS002G003082P02LogY_exact q11EdgeS002G003082P02LogH0_exact q11EdgeS002G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02LogDown = N3.frac (993940783717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P02LogUp = N3.frac (496970391859) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082P02LogY = N3.frac (-105570844059) (2093452411493) := rfl
  have hBridge7 : q11EdgeS002G003082P02LogH0 = N3.frac (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988) (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865) := rfl
  have hBridge8 : q11EdgeS002G003082P02LogP6 = N3.frac (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881) (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (993940783717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993940783716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093452411493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093452411492 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105570844059 : Int) * 1 < (0 : Int) * 2093452411493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105570844058 rfl
  have hBridge16 : q11EdgeS002G003082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P02LogY) = N3.frac (105570844059) (2093452411493) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105570844059) (2093452411493))
  have hInt18 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105570844059 : Int) * (622960076700252502141255174217556688434051486799104247421315186585828323608163470899833981096153205683616770840448927784258988 : Int) * (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) = (-65766421112305036189479013587848554494663698418445331565400218435740970570982814005746557627291143961998058605514172124665758017017152292 : Int) * 2093452411493 * 622431636832522423223703736835747529324319066432848578086463715582540182876388110298797897091652507001262089775097287854295865 := rfl
  have hBridge22 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0) = N3.frac (-65766421112305036189479013587848554494663698418445331565400218435740970570982814005746557627291143961998058605514172124665758017017152292) (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65766421112305036189479013587848554494663698418445331565400218435740970570982814005746557627291143961998058605514172124665758017017152292 : Int) * (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) = (-131532842224610072378958027175697108989327396836890663130800436871481941141965628011493115254582287923996117211028344249331516034034304584 : Int) * 1 * 1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) = N3.frac (-131532842224610072378958027175697108989327396836890663130800436871481941141965628011493115254582287923996117211028344249331516034034304584) (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14832699832444241746442068142631293608253942118244383358226575607998701508482380608341196949514152880071359745909876190129450057697419727280972890216432602239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105570844059 : Int) * (1916584299091357670063378018319810539694182932355939600077861050797645013880715346999667655450286677454339104096928634446018119068881 : Int) * (14832699832444241746442068142631293608253942118244383358226575607998701508482380608341196949514152880071359745909876190129450057697419727280972890216432602239093 : Int) = (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 2093452411493 * 7085281590836792096612665554880506662588687970699784007973602841105001506441034099850749909541522974064581647514717466345450327406135011430048853201 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) = N3.frac (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979) (14832699832444241746442068142631293608253942118244383358226575607998701508482380608341196949514152880071359745909876190129450057697419727280972890216432602239093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093452411493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105570844059 : Int) * (-105570844059 : Int) * (4382542999185856998489049 : Int) = (11145203115329695595481 : Int) * 2093452411493 * 2093452411493 := rfl
  have hBridge37 : (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) = N3.frac (11145203115329695595481) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P02LogY ^ 2) = (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogY) := pow_two q11EdgeS002G003082P02LogY
  have hBridge39 : (q11EdgeS002G003082P02LogY ^ 2) = N3.frac (11145203115329695595481) (4382542999185856998489049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4382542999185856998489049 - (11145203115329695595481 : Int) * 1) * (4382542999185856998489049 : Int) = (4371397796070527302893568 : Int) * 1 * 4382542999185856998489049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2)) = N3.frac (4371397796070527302893568) (4382542999185856998489049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14832699832444241746442068142631293608253942118244383358226575607998701508482380608341196949514152880071359745909876190129450057697419727280972890216432602239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4382542999185856998489049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14794978935601468493297633921979751000639073236703518435130254722534466776404381778782545064425251047600609239089970874585463990506768060015984968206112287358976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4371397796070527302893568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 4382542999185856998489049 * (14794978935601468493297633921979751000639073236703518435130254722534466776404381778782545064425251047600609239089970874585463990506768060015984968206112287358976 : Int) = (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 14832699832444241746442068142631293608253942118244383358226575607998701508482380608341196949514152880071359745909876190129450057697419727280972890216432602239093 * (4371397796070527302893568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))) = N3.frac (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979) (14794978935601468493297633921979751000639073236703518435130254722534466776404381778782545064425251047600609239089970874585463990506768060015984968206112287358976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14794978935601468493297633921979751000639073236703518435130254722534466776404381778782545064425251047600609239089970874585463990506768060015984968206112287358976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * (7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 : Int) = (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 1 * 14794978935601468493297633921979751000639073236703518435130254722534466776404381778782545064425251047600609239089970874585463990506768060015984968206112287358976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2)))) = N3.frac (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979) (7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G003082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G003082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((496970391859 : Int) * 1099511627776 - (993940783717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993940783717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (993940783717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (993940783717 : Int) = (1 : Int) * 1099511627776 * (993940783717 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) / q11EdgeS002G003082P02LogDown) = N3.frac (1) (993940783717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-131532842224610072378958027175697108989327396836890663130800436871481941141965628011493115254582287923996117211028344249331516034034304584 : Int) * 7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 - (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445) * (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) = (-41070169757968072839934259230171868331493719002271983540780019230838206319578150020260325480178622831781363539182464166899271540456503315276504355531433745004253 : Int) * 1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 * 7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) = N3.frac (-41070169757968072839934259230171868331493719002271983540780019230838206319578150020260325480178622831781363539182464166899271540456503315276504355531433745004253) (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41070169757968072839934259230171868331493719002271983540780019230838206319578150020260325480178622831781363539182464166899271540456503315276504355531433745004253 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840) * (38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000 : Int) = (49873372717200140695061334639479923046652957035828283355734283212313939657220887069124664546523688707678791677653860530210038884934032439862927881648098167456497600984106910131 : Int) * 406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogK : Rat) * L2.lo)) = N3.frac (49873372717200140695061334639479923046652957035828283355734283212313939657220887069124664546523688707678791677653860530210038884934032439862927881648098167456497600984106910131) (38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-131532842224610072378958027175697108989327396836890663130800436871481941141965628011493115254582287923996117211028344249331516034034304584 : Int) * 7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 + (202335422165301535980854453418809163676479215901168245002242693252028059324839890325469987578368356252377264651522620887952394701709330330627979 : Int) * 1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445) * (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) = (-41070169757968050583037821047002910437503842933263979128066270102331256072881892297173799747790687030082729918663276405400159872968205640513087167505097375926563 : Int) * 1303031011116579267067658534877791118511312482514005325144423580846913627129147914634811726445557192022171187834198075277259658203748376445 * 7397489467800734246648816960989875500319536618351759217565127361267233388202190889391272532212625523800304619544985437292731995253384030007992484103056143679488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) = N3.frac (-41070169757968050583037821047002910437503842933263979128066270102331256072881892297173799747790687030082729918663276405400159872968205640513087167505097375926563) (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993940783717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41070169757968050583037821047002910437503842933263979128066270102331256072881892297173799747790687030082729918663276405400159872968205640513087167505097375926563 : Int) * 993940783717 + (1 : Int) * 406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840) * (58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120 : Int) = (-5867167108222672624185999038501048663887960444264417878967868727607849752711036502092973607341690076381637032672565966329928693128204644591329972106860475494149 : Int) * 406861920729040383565684932854443152517574514009346756966082004869697836351120498916519989271694403809016754074974199051100259738936121650439586625668087902371840 * 993940783717 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) / q11EdgeS002G003082P02LogDown)) = N3.frac (-5867167108222672624185999038501048663887960444264417878967868727607849752711036502092973607341690076381637032672565966329928693128204644591329972106860475494149) (58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5867167108222672624185999038501048663887960444264417878967868727607849752711036502092973607341690076381637032672565966329928693128204644591329972106860475494149 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120) * (5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000 : Int) = (7124767531034168676186865808097234539809650373814946926297656532041753598140083685047879197486404247261768217235206001873874957694937831304502347326709808625285740685414519307 : Int) * 58123131532720054795097847550634736073939216287049536709440286409956833764445785559502855610242057687002393439282028435871465676990874521491369517952583986053120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) / q11EdgeS002G003082P02LogDown)) + ((q11EdgeS002G003082P02LogK : Rat) * L2.hi)) = N3.frac (7124767531034168676186865808097234539809650373814946926297656532041753598140083685047879197486404247261768217235206001873874957694937831304502347326709808625285740685414519307) (5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413257937973 : Int) * 38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000 ≤ (49873372717200140695061334639479923046652957035828283355734283212313939657220887069124664546523688707678791677653860530210038884934032439862927881648098167456497600984106910131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6369172865905124323340081625118993898277636546775307564096242305959656619195961088450703872393777525736449623762961432446389264652960214385874944925293293874328263745555398656 rfl
  have hInt115 : (49873372717200140695061334639479923046652957035828283355734283212313939657220887069124664546523688707678791677653860530210038884934032439862927881648098167456497600984106910131 : Int) * 1099511627776 < ((1413257937973 : Int)+1) * 38801376412300146442955487523502650501019908333716083237274361121148856768714952365543364455384674435521769912240428834066415761846172490161856329504784384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32432203546395022119615405898383656602742271786940775673178118815189200149518991277092660582990896909785320288477467401620026497193212275775981384579491090125671736254444601343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogK : Rat) * L2.lo))) = N3.frac (1413257937973) 1099511627776 := root129_rdn_cert (1413257937973 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413257937975 : Int)-1) * 5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000 < (7124767531034168676186865808097234539809650373814946926297656532041753598140083685047879197486404247261768217235206001873874957694937831304502347326709808625285740685414519307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1498967493528571165062317436588436330992030979711352614663582508284633775647206311269113863545482595762444153572625990745089328383825749093355892642541286141948064544149471231 rfl
  have hInt119 : (7124767531034168676186865808097234539809650373814946926297656532041753598140083685047879197486404247261768217235206001873874957694937831304502347326709808625285740685414519307 : Int) * 1099511627776 ≤ (1413257937975 : Int) * 5543053773185735206136498217643235785859986904816583319610623017306979538387850337934766350769239205074538558891489833438059394549453212880265189929254912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4044086279657164041074180781054799454867955925105230704947040509022345762740644026665652487223756609312094405318863842692970066165627463786909297286713625858051935455850528768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) / q11EdgeS002G003082P02LogDown)) + ((q11EdgeS002G003082P02LogK : Rat) * L2.hi))) = N3.frac (1413257937975) 1099511627776 := root129_rup_cert (1413257937975 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P02LogPositive.lo = N3.frac (1413257937973) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082P02LogPositive.hi = N3.frac (1413257937975) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413257937973 : Int) * 1099511627776 = (1413257937973 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogK : Rat) * L2.lo))) = q11EdgeS002G003082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413257937975 : Int) * 1099511627776 = (1413257937975 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P02LogY * q11EdgeS002G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P02LogY) * q11EdgeS002G003082P02LogP6) / ((1 : Rat) - (q11EdgeS002G003082P02LogY ^ 2))))) + ((q11EdgeS002G003082P02LogUp - q11EdgeS002G003082P02LogDown) / q11EdgeS002G003082P02LogDown)) + ((q11EdgeS002G003082P02LogK : Rat) * L2.hi))) = q11EdgeS002G003082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P02LogValue : QI := ⟨((1413257937973 : Rat) / 1099511627776), ((1413257937975 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P02LogValue_exact : logI q11EdgeS002G003082P02LogArgument = q11EdgeS002G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P02LogArgument q11EdgeS002G003082P02LogK q11EdgeS002G003082P02LogPositive q11EdgeS002G003082P02LogValue q11EdgeS002G003082P02LogK_exact q11EdgeS002G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02LogArgument = N3.frac (5696469025674496405152908045953782902971801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (5696469025674496405152908045953782902971801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5696469025674496405152908045953782902971800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P02LogPositive.lo = N3.frac (1413257937973) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P02LogPositive.hi = N3.frac (1413257937975) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P02LogValue.lo = N3.frac (1413257937973) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P02LogValue.hi = N3.frac (1413257937975) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413257937973 : Int) * 1099511627776 = (1413257937973 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P02LogPositive.lo = q11EdgeS002G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1413257937975 : Int) * 1099511627776 = (1413257937975 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P02LogPositive.hi = q11EdgeS002G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P02AtanMagnitude : Rat := ((2379657291953799825349 : Rat) / 183576138225000000000)
def q11EdgeS002G003082P02AtanReduced : Rat := ((183576138225000000000 : Rat) / 2379657291953799825349)
def q11EdgeS002G003082P02AtanRatio : Rat := ((183576138225000000000 : Rat) / 2379657291953799825349)
def q11EdgeS002G003082P02AtanDown : Rat := ((42410329261 : Rat) / 549755813888)
def q11EdgeS002G003082P02AtanUp : Rat := ((84820658523 : Rat) / 1099511627776)
def q11EdgeS002G003082P02AtanIndex : Nat := 0
theorem q11EdgeS002G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P02AtanArgument = q11EdgeS002G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P02AtanArgument = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (2379657291953799825349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379657291953799825349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P02AtanMagnitude = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379657291953799825349 : Int) * 183576138225000000000 = (2379657291953799825349 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082P02AtanArgument = q11EdgeS002G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P02AtanMagnitude = q11EdgeS002G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P02AtanMagnitude = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (2379657291953799825349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2196081153728799825348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (2379657291953799825349 : Int) = (183576138225000000000 : Int) * 1 * (2379657291953799825349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P02AtanMagnitude) = N3.frac (183576138225000000000) (2379657291953799825349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P02AtanReduced = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hInt14 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 2379657291953799825349 = (183576138225000000000 : Int) * 2379657291953799825349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P02AtanMagnitude) = q11EdgeS002G003082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P02AtanIndex_exact : atIdx q11EdgeS002G003082P02AtanReduced = q11EdgeS002G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P02AtanReduced = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2379657291953799825349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379657291953799825348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 2379657291953799825349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 911048186153799825348 rfl
  have hBridge13 : q11EdgeS002G003082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P02AtanIndex]
theorem q11EdgeS002G003082P02AtanRatio_exact : (q11EdgeS002G003082P02AtanReduced - (q11EdgeS002G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P02AtanReduced * ((q11EdgeS002G003082P02AtanIndex : Rat) / 4)) = q11EdgeS002G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P02AtanReduced = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 2379657291953799825349) * (2379657291953799825349 : Int) = (183576138225000000000 : Int) * 2379657291953799825349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P02AtanReduced - ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (2379657291953799825349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2379657291953799825349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P02AtanReduced * ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P02AtanReduced * ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (2379657291953799825349 : Int) = (183576138225000000000 : Int) * 2379657291953799825349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P02AtanReduced - ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P02AtanReduced * ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (2379657291953799825349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P02AtanRatio = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hInt35 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2379657291953799825349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 2379657291953799825349 = (183576138225000000000 : Int) * 2379657291953799825349 := rfl
  have hBridge38 : ((q11EdgeS002G003082P02AtanReduced - ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P02AtanReduced * ((q11EdgeS002G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P02AtanDown_exact : rdn q11EdgeS002G003082P02AtanRatio = q11EdgeS002G003082P02AtanDown := by
  have hBridge1 : q11EdgeS002G003082P02AtanRatio = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hInt2 : 0 < (2379657291953799825349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84820658522 : Int) * 2379657291953799825349 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401212151329231525822 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((84820658522 : Int)+1) * 2379657291953799825349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1978445140624568299526 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P02AtanRatio) = N3.frac (84820658522) 1099511627776 := root129_rdn_cert (84820658522 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84820658522 : Int) * 549755813888 = (42410329261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P02AtanRatio) = q11EdgeS002G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P02AtanUp_exact : rup q11EdgeS002G003082P02AtanRatio = q11EdgeS002G003082P02AtanUp := by
  have hBridge1 : q11EdgeS002G003082P02AtanRatio = N3.frac (183576138225000000000) (2379657291953799825349) := rfl
  have hInt2 : 0 < (2379657291953799825349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84820658523 : Int)-1) * 2379657291953799825349 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401212151329231525821 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (84820658523 : Int) * 2379657291953799825349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1978445140624568299527 rfl
  have hBridge5 : (rup q11EdgeS002G003082P02AtanRatio) = N3.frac (84820658523) 1099511627776 := root129_rup_cert (84820658523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P02AtanUp = N3.frac (84820658523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84820658523 : Int) * 1099511627776 = (84820658523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P02AtanRatio) = q11EdgeS002G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P02AtanH0 : Rat := ((8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G003082P02AtanH1 : Rat := ((9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G003082P02AtanH2 : Rat := ((19050689772617910370609580936550986278486596907605738836279882850727321117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G003082P02AtanH3 : Rat := ((9001387654216697196743014307652455659428237719599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G003082P02AtanH4 : Rat := ((3308358279687992335186895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P02AtanP1 : Rat := ((1798636028026432806121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G003082P02AtanP2 : Rat := ((3235091561314702778821437748015430375066641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G003082P02AtanP3 : Rat := ((5818752236144908012123868034759065581392176127162458834007709561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G003082P02AtanP4 : Rat := ((10465817410089601329076003407981061375506110049095971404748707962403633216245191022881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G003082P02AtanP5 : Rat := ((18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G003082P02AtanP6 : Rat := ((33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G003082P02AtanH6_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 6 0 = q11EdgeS002G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P02AtanH5_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 5 1 = q11EdgeS002G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1798636028026432806121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH6)) = q11EdgeS002G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 5 0 q11EdgeS002G003082P02AtanH6 q11EdgeS002G003082P02AtanH5 q11EdgeS002G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d187b5a64c8d527 : q11EdgeS002G003082P02AtanH4 = N3.frac (3308358279687992335186895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanH4_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 4 2 = q11EdgeS002G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH4 = N3.frac (3308358279687992335186895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d187b5a64c8d527
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1798636028026432806121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1798636028026432806121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH5) = N3.frac (-1798636028026432806121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1798636028026432806121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308358279687992335186895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH5)) = N3.frac (3308358279687992335186895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308358279687992335186895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308358279687992335186895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH5)) = q11EdgeS002G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 4 1 q11EdgeS002G003082P02AtanH5 q11EdgeS002G003082P02AtanH4 q11EdgeS002G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f98fd75f40d1ed8b : q11EdgeS002G003082P02AtanH3 = N3.frac (9001387654216697196743014307652455659428237719599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanH3_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 3 3 = q11EdgeS002G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH3 = N3.frac (9001387654216697196743014307652455659428237719599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f98fd75f40d1ed8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH4 = N3.frac (3308358279687992335186895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d187b5a64c8d527
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1798636028026432806121 : Int) * (3308358279687992335186895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5950532395466372806040799254220789241834984295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH4) = N3.frac (-5950532395466372806040799254220789241834984295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5950532395466372806040799254220789241834984295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001387654216697196743014307652455659428237719599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH4)) = N3.frac (9001387654216697196743014307652455659428237719599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001387654216697196743014307652455659428237719599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001387654216697196743014307652455659428237719599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH4)) = q11EdgeS002G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 3 2 q11EdgeS002G003082P02AtanH4 q11EdgeS002G003082P02AtanH3 q11EdgeS002G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e02882039fef5977 : q11EdgeS002G003082P02AtanH2 = N3.frac (19050689772617910370609580936550986278486596907605738836279882850727321117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanH2_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 2 4 = q11EdgeS002G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH2 = N3.frac (19050689772617910370609580936550986278486596907605738836279882850727321117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e02882039fef5977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH3 = N3.frac (9001387654216697196743014307652455659428237719599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f98fd75f40d1ed8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1798636028026432806121 : Int) * (9001387654216697196743014307652455659428237719599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16190220137106489631912462736185655141575432650114538926126859528865479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH3) = N3.frac (-16190220137106489631912462736185655141575432650114538926126859528865479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16190220137106489631912462736185655141575432650114538926126859528865479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19050689772617910370609580936550986278486596907605738836279882850727321117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH3)) = N3.frac (19050689772617910370609580936550986278486596907605738836279882850727321117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19050689772617910370609580936550986278486596907605738836279882850727321117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19050689772617910370609580936550986278486596907605738836279882850727321117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH3)) = q11EdgeS002G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 2 3 q11EdgeS002G003082P02AtanH3 q11EdgeS002G003082P02AtanH2 q11EdgeS002G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fb011672fc09aca : q11EdgeS002G003082P02AtanH1 = N3.frac (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanH1_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 1 5 = q11EdgeS002G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH1 = N3.frac (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fb011672fc09aca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH2 = N3.frac (19050689772617910370609580936550986278486596907605738836279882850727321117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e02882039fef5977
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1798636028026432806121 : Int) * (19050689772617910370609580936550986278486596907605738836279882850727321117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34265256983785264659884151393901064288900544335863636619847611431903852069247271338923370157157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH2) = N3.frac (-34265256983785264659884151393901064288900544335863636619847611431903852069247271338923370157157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34265256983785264659884151393901064288900544335863636619847611431903852069247271338923370157157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH2)) = N3.frac (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH2)) = q11EdgeS002G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 1 4 q11EdgeS002G003082P02AtanH2 q11EdgeS002G003082P02AtanH1 q11EdgeS002G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66e2d9c8b950ebb2 : q11EdgeS002G003082P02AtanH0 = N3.frac (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanH0_exact : hsum (-q11EdgeS002G003082P02AtanDown ^ 2) 0 6 = q11EdgeS002G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge8 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (-1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P02AtanH0 = N3.frac (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66e2d9c8b950ebb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P02AtanH1 = N3.frac (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fb011672fc09aca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1798636028026432806121 : Int) * (9602707502737508271145780186988257890266270249890440852789656517609751551355127085209987608013723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17271775681023417509087325717371487760598127932354466785211664762870922477120386383073258706269695155227683285966398483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH1) = N3.frac (-17271775681023417509087325717371487760598127932354466785211664762870922477120386383073258706269695155227683285966398483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17271775681023417509087325717371487760598127932354466785211664762870922477120386383073258706269695155227683285966398483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH1)) = N3.frac (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P02AtanDown ^ 2)) * q11EdgeS002G003082P02AtanH1)) = q11EdgeS002G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P02AtanDown ^ 2) 0 5 q11EdgeS002G003082P02AtanH1 q11EdgeS002G003082P02AtanH0 q11EdgeS002G003082P02AtanH1_exact hBridge33
theorem q11EdgeS002G003082P02AtanP0_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_322505968d97deed : q11EdgeS002G003082P02AtanP1 = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP1_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP1 = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_322505968d97deed
  have hBridge2 : q11EdgeS002G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP0 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798636028026432806121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1798636028026432806121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP0 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 0 q11EdgeS002G003082P02AtanP0 q11EdgeS002G003082P02AtanP1 q11EdgeS002G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_282b72c020210b2a : q11EdgeS002G003082P02AtanP2 = N3.frac (3235091561314702778821437748015430375066641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP2_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP2 = N3.frac (3235091561314702778821437748015430375066641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_282b72c020210b2a
  have hBridge2 : q11EdgeS002G003082P02AtanP1 = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_322505968d97deed
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1798636028026432806121 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3235091561314702778821437748015430375066641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP1 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (3235091561314702778821437748015430375066641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3235091561314702778821437748015430375066641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3235091561314702778821437748015430375066641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP1 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 1 q11EdgeS002G003082P02AtanP1 q11EdgeS002G003082P02AtanP2 q11EdgeS002G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2403871ec0503e30 : q11EdgeS002G003082P02AtanP3 = N3.frac (5818752236144908012123868034759065581392176127162458834007709561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP3_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP3 = N3.frac (5818752236144908012123868034759065581392176127162458834007709561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2403871ec0503e30
  have hBridge2 : q11EdgeS002G003082P02AtanP2 = N3.frac (3235091561314702778821437748015430375066641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_282b72c020210b2a
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3235091561314702778821437748015430375066641 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5818752236144908012123868034759065581392176127162458834007709561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP2 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (5818752236144908012123868034759065581392176127162458834007709561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5818752236144908012123868034759065581392176127162458834007709561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5818752236144908012123868034759065581392176127162458834007709561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP2 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 2 q11EdgeS002G003082P02AtanP2 q11EdgeS002G003082P02AtanP3 q11EdgeS002G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82c50ea43a3649d2 : q11EdgeS002G003082P02AtanP4 = N3.frac (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP4_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP4 = N3.frac (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82c50ea43a3649d2
  have hBridge2 : q11EdgeS002G003082P02AtanP3 = N3.frac (5818752236144908012123868034759065581392176127162458834007709561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2403871ec0503e30
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5818752236144908012123868034759065581392176127162458834007709561 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP3 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP3 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 3 q11EdgeS002G003082P02AtanP3 q11EdgeS002G003082P02AtanP4 q11EdgeS002G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be10c5ac456ecd6f : q11EdgeS002G003082P02AtanP5 = N3.frac (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP5_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP5 = N3.frac (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be10c5ac456ecd6f
  have hBridge2 : q11EdgeS002G003082P02AtanP4 = N3.frac (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_82c50ea43a3649d2
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10465817410089601329076003407981061375506110049095971404748707962403633216245191022881 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP4 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP4 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 4 q11EdgeS002G003082P02AtanP4 q11EdgeS002G003082P02AtanP5 q11EdgeS002G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c51167bc9b42cfbb : q11EdgeS002G003082P02AtanP6 = N3.frac (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanP6_exact : (q11EdgeS002G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P02AtanP6 = N3.frac (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c51167bc9b42cfbb
  have hBridge2 : q11EdgeS002G003082P02AtanP5 = N3.frac (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be10c5ac456ecd6f
  have hBridge3 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42410329261 : Int) * (42410329261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1798636028026432806121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P02AtanDown ^ 2) = (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanDown) := pow_two q11EdgeS002G003082P02AtanDown
  have hBridge10 : (q11EdgeS002G003082P02AtanDown ^ 2) = N3.frac (1798636028026432806121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18824196256533448581131468461015169649821224927815417583417440031093526797131579649446943758574423147854601 : Int) * (1798636028026432806121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P02AtanP5 * (q11EdgeS002G003082P02AtanDown ^ 2)) = N3.frac (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P02AtanP5 * (q11EdgeS002G003082P02AtanDown ^ 2)) = q11EdgeS002G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P02AtanDown ^ 2) 5 q11EdgeS002G003082P02AtanP5 q11EdgeS002G003082P02AtanP6 q11EdgeS002G003082P02AtanP5_exact hBridge19
def q11EdgeS002G003082P02AtanSeries : QI := ⟨((1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Rat) / (45045 * 2 ^ 507)), ((1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G003082P02AtanShifted : QI := ⟨((1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Rat) / (45045 * 2 ^ 507)), ((1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G003082P02AtanPositive : QI := ⟨((537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G003082P02AtanValue : QI := ⟨((1642455830597 : Rat) / 1099511627776), ((1642455830599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c26517901fda7e7b : q11EdgeS002G003082P02AtanSeries.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712a54fe9f1e0857 : q11EdgeS002G003082P02AtanSeries.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanSeries_exact : atser q11EdgeS002G003082P02AtanRatio = q11EdgeS002G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P02AtanRatio q11EdgeS002G003082P02AtanDown q11EdgeS002G003082P02AtanUp q11EdgeS002G003082P02AtanH0 q11EdgeS002G003082P02AtanP6 q11EdgeS002G003082P02AtanSeries
    q11EdgeS002G003082P02AtanDown_exact q11EdgeS002G003082P02AtanUp_exact q11EdgeS002G003082P02AtanH0_exact q11EdgeS002G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02AtanDown = N3.frac (42410329261) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G003082P02AtanUp = N3.frac (84820658523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P02AtanH0 = N3.frac (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66e2d9c8b950ebb2
  have hBridge7 : q11EdgeS002G003082P02AtanP6 = N3.frac (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c51167bc9b42cfbb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42410329261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42410329261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42410329261 : Int) * (8720517118431416292605912606890476309653884852686062986299001880562660337570101038804154425977009197350050139844473117677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (369840002318863296815976673373615957657541449550196411514725601550320620858453393724722326900375411675640955105663200251744769446697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) = N3.frac (369840002318863296815976673373615957657541449550196411514725601550320620858453393724722326900375411675640955105663200251744769446697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42410329261 : Int) * (33857877585641367335141142804424168231342639140454157300226980156511385071856345619493580462461991602294845022581483185330812721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) = N3.frac (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat)) = N3.frac (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((369840002318863296815976673373615957657541449550196411514725601550320620858453393724722326900375411675640955105663200251744769446697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) - ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat))) = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((369840002318863296815976673373615957657541449550196411514725601550320620858453393724722326900375411675640955105663200251744769446697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1435923736485682114545586002243449902197297346055366836178913058473361153992587762214937767488809714551141340610647682091614852706337329181 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1453104665771231513841067462563533021230429449851466813637889905223189701206289963822706316940419487173059670569346450723897677005015788413119144911818889349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) + ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat))) = N3.frac (1453104665771231513841067462563533021230429449851466813637889905223189701206289963822706316940419487173059670569346450723897677005015788413119144911818889349) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84820658523 : Int) * 549755813888 - (42410329261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G003082P02AtanUp - q11EdgeS002G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1453104665771231513841067462563533021230429449851466813637889905223189701206289963822706316940419487173059670569346450723897677005015788413119144911818889349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) + ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P02AtanUp - q11EdgeS002G003082P02AtanDown)) = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P02AtanSeries.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c26517901fda7e7b
  have hBridge52 : q11EdgeS002G003082P02AtanSeries.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_712a54fe9f1e0857
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) - ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat))) = q11EdgeS002G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanH0) + ((q11EdgeS002G003082P02AtanDown * q11EdgeS002G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P02AtanUp - q11EdgeS002G003082P02AtanDown)) = q11EdgeS002G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ced053de82e0de2d : q11EdgeS002G003082P02AtanShifted.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ff3dd79373d949d : q11EdgeS002G003082P02AtanShifted.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanShifted_exact : atanS q11EdgeS002G003082P02AtanReduced = q11EdgeS002G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P02AtanReduced q11EdgeS002G003082P02AtanRatio q11EdgeS002G003082P02AtanIndex q11EdgeS002G003082P02AtanSeries q11EdgeS002G003082P02AtanShifted
    q11EdgeS002G003082P02AtanIndex_exact q11EdgeS002G003082P02AtanRatio_exact q11EdgeS002G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02AtanSeries.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c26517901fda7e7b
  have hBridge5 : q11EdgeS002G003082P02AtanSeries.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_712a54fe9f1e0857
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P02AtanSeries.lo) = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P02AtanSeries.hi) = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P02AtanShifted.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ced053de82e0de2d
  have hBridge17 : q11EdgeS002G003082P02AtanShifted.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ff3dd79373d949d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P02AtanSeries.lo) = q11EdgeS002G003082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P02AtanSeries.hi) = q11EdgeS002G003082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_daebdc0eb403a07f : q11EdgeS002G003082P02AtanPositive.lo = N3.frac (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9875e5565a9cddb : q11EdgeS002G003082P02AtanPositive.hi = N3.frac (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P02AtanPositive_exact : atanP q11EdgeS002G003082P02AtanMagnitude = q11EdgeS002G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P02AtanMagnitude q11EdgeS002G003082P02AtanReduced q11EdgeS002G003082P02AtanShifted q11EdgeS002G003082P02AtanPositive
    q11EdgeS002G003082P02AtanReduced_exact q11EdgeS002G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02AtanMagnitude = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (2379657291953799825349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2196081153728799825348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P02AtanShifted.lo = N3.frac (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ced053de82e0de2d
  have hBridge24 : q11EdgeS002G003082P02AtanShifted.hi = N3.frac (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ff3dd79373d949d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1453104665788396939066773501389532050431605374685749724201408414194191987002960480177093077482206497477319313616330630913395206464039891692473825186675071109 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P02AtanShifted.hi) = N3.frac (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1453104665771221562889573616786479220319433902743644586367281741531014981338794743429909148307227337654330973118024611314407245216578893522189889994127665019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P02AtanShifted.lo) = N3.frac (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P02AtanPositive.lo = N3.frac (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daebdc0eb403a07f
  have hBridge46 : q11EdgeS002G003082P02AtanPositive.hi = N3.frac (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9875e5565a9cddb
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P02AtanShifted.hi) = q11EdgeS002G003082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P02AtanShifted.lo) = q11EdgeS002G003082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P02AtanValue_exact : atanI q11EdgeS002G003082P02AtanArgument = q11EdgeS002G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P02AtanArgument q11EdgeS002G003082P02AtanMagnitude q11EdgeS002G003082P02AtanPositive q11EdgeS002G003082P02AtanValue
    q11EdgeS002G003082P02AtanMagnitude_exact q11EdgeS002G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02AtanArgument = N3.frac (2379657291953799825349) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (2379657291953799825349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379657291953799825349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P02AtanPositive.lo = N3.frac (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_daebdc0eb403a07f
  have hBridge10 : q11EdgeS002G003082P02AtanPositive.hi = N3.frac (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9875e5565a9cddb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1642455830597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69854782211438985244666843654597937162528565900562571003621264447838773229498917201738036296851486946491917523506914159530395415855457478130986902580305742201263275114496 rfl
  have hInt13 : (537747435505696089387867476316035804260980007689421010396861132887778434187955048278082323752854334114563503716677118872293437754143089111873989161414185665028776116507471 : Int) * 1099511627776 < ((1642455830597 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 290130276217959722115548317218446994018132178640477110251932592182752893906850119235559086039135702406197757004144314840982766989196806999620926000894894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P02AtanPositive.lo) = N3.frac (1642455830597) 1099511627776 := root129_rdn_cert (1642455830597 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1642455830599 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70063470768749989678799384048261490810741249370838051845050475506923219323134468391443331726169213807846309881718493237797738960681969246053163575101247210190240871350271 rfl
  have hInt17 : (537747435506023683692363627434504453645562674374029634440774970375574136394895158426316762671249762612465556735932776933600571300721259925346631251983823476866083044306097 : Int) * 1099511627776 ≤ (1642455830599 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289921587660648717681415776824783440369919495170201629410503381123668447813214568045853790609817975544843364645932735762715423444370295231698749328373952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G003082P02AtanPositive.hi) = N3.frac (1642455830599) 1099511627776 := root129_rup_cert (1642455830599 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P02AtanValue.lo = N3.frac (1642455830597) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P02AtanValue.hi = N3.frac (1642455830599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642455830597 : Int) * 1099511627776 = (1642455830597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P02AtanPositive.lo) = q11EdgeS002G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642455830599 : Int) * 1099511627776 = (1642455830599 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P02AtanPositive.hi) = q11EdgeS002G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P02 : EV := ⟨⟨((-252326376925 : Rat) / 549755813888), ((-504652753847 : Rat) / 1099511627776)⟩, ⟨((1413257937973 : Rat) / 2199023255552), ((1413257937975 : Rat) / 2199023255552)⟩, ⟨((1642455830597 : Rat) / 1099511627776), ((1642455830599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P02AtU_exact : edge q11EdgeS002G003082P02U q11EdgeS002G003082Y = q11EdgeS002G003082P02 := by
  refine q11Edge082_exact q11EdgeS002G003082P02U q11EdgeS002G003082Y q11EdgeS002G003082P02LogArgument q11EdgeS002G003082P02AtanArgument q11EdgeS002G003082P02LogValue q11EdgeS002G003082P02AtanValue q11EdgeS002G003082P02
    q11EdgeS002G003082P02LogArgument_exact q11EdgeS002G003082P02AtanArgument_exact q11EdgeS002G003082P02LogValue_exact q11EdgeS002G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P02U = N3.frac (2379657291953799825349) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (2379657291953799825349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379657291953799825349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P02LogValue.lo = N3.frac (1413257937973) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P02LogValue.hi = N3.frac (1413257937975) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1413257937973 : Int) * (2199023255552 : Int) = (1413257937973 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) = N3.frac (1413257937973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1413257937975 : Int) * (2199023255552 : Int) = (1413257937975 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) = N3.frac (1413257937975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P02AtanValue.lo = N3.frac (1642455830597) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P02AtanValue.hi = N3.frac (1642455830599) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1413257937973 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785765317579 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-785765317579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2379657291953799825349 : Int) * (-785765317579 : Int) * (2760084348938792638086916341760000 : Int) = (-1869852167741260641161151719510071 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1869852167741260641161151719510071) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1642455830597 : Int) * (4312631795216863497010806784 : Int) = (942236558081662675844765625 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.lo) = N3.frac (942236558081662675844765625) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1869852167741260641161151719510071 : Int) * 4312631795216863497010806784 + (942236558081662675844765625 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-1266820770568996528620501719510071 : Int) * 2760084348938792638086916341760000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.lo)) = N3.frac (-1266820770568996528620501719510071) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1413257937975 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785765317577 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-785765317577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2379657291953799825349 : Int) * (-785765317577 : Int) * (2760084348938792638086916341760000 : Int) = (-1869852167736501326577244119859373 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1869852167736501326577244119859373) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1642455830599 : Int) * (4312631795216863497010806784 : Int) = (942236558082810026708671875 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.hi) = N3.frac (942236558082810026708671875) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1869852167736501326577244119859373 : Int) * 4312631795216863497010806784 + (942236558082810026708671875 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-1266820770563502909483694119859373 : Int) * 2760084348938792638086916341760000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.hi)) = N3.frac (-1266820770563502909483694119859373) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-504652753850 : Int) * 2760084348938792638086916341760000 ≤ (-1266820770568996528620501719510071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1482023002247510139426613340667904 rfl
  have hInt80 : (-1266820770568996528620501719510071 : Int) * 1099511627776 < ((-504652753850 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278061346691282498660303001092095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.lo))) = N3.frac (-504652753850) 1099511627776 := root129_rdn_cert (-504652753850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-504652753847 : Int)-1) * 2760084348938792638086916341760000 < (-1266820770563502909483694119859373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002152423862632791319067651735551 rfl
  have hInt84 : (-1266820770563502909483694119859373 : Int) * 1099511627776 ≤ (-504652753847 : Int) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757931925076159846767848690024448 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.hi))) = N3.frac (-504652753847) 1099511627776 := root129_rup_cert (-504652753847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P02.g.lo = N3.frac (-252326376925) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-504652753850 : Int) * 549755813888 = (-252326376925 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.lo))) = q11EdgeS002G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P02.g.hi = N3.frac (-504652753847) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-504652753847 : Int) * 1099511627776 = (-504652753847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P02AtanValue.hi))) = q11EdgeS002G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P02.l.lo = N3.frac (1413257937973) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1413257937973 : Int) * 2199023255552 = (1413257937973 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.lo) = q11EdgeS002G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P02.l.hi = N3.frac (1413257937975) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1413257937975 : Int) * 2199023255552 = (1413257937975 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P02LogValue.hi) = q11EdgeS002G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P02.a.lo = N3.frac (1642455830597) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1642455830597 : Int) * 1099511627776 = (1642455830597 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P02AtanValue.lo = q11EdgeS002G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P02.a.hi = N3.frac (1642455830599) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1642455830599 : Int) * 1099511627776 = (1642455830599 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P02AtanValue.hi = q11EdgeS002G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P02_exact : edge (q11EdgeS002G003082X - pinnedEdge 2) q11EdgeS002G003082Y = q11EdgeS002G003082P02 := by
  rw [q11EdgeS002G003082P02U_exact]
  exact q11EdgeS002G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
