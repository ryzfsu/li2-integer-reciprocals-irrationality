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
def q11EdgeS004G033082P05U : Rat := ((189330242823522918853 : Rat) / 204973182965740422500)
def q11EdgeS004G033082P05LogArgument : Rat := ((75769260189901550096198765228164822835609 : Rat) / 42014005735106899704353353650478506250000)
def q11EdgeS004G033082P05AtanArgument : Rat := ((189330242823522918853 : Rat) / 199808206393750000000)
theorem q11EdgeS004G033082P05U_exact : q11EdgeS004G033082X - pinnedEdge 5 = q11EdgeS004G033082P05U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (28 : Int) * 409946365931480845000) * (204973182965740422500 : Int) = (189330242823522918853 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 5) = N3.frac (189330242823522918853) (204973182965740422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P05U = N3.frac (189330242823522918853) (204973182965740422500) := rfl
  have hInt9 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (189330242823522918853 : Int) * 204973182965740422500 = (189330242823522918853 : Int) * 204973182965740422500 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 5) = q11EdgeS004G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P05LogArgument_exact : q11EdgeS004G033082P05U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P05LogArgument := by
  have hBridge1 : q11EdgeS004G033082P05U = N3.frac (189330242823522918853) (204973182965740422500) := rfl
  have hInt2 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189330242823522918853 : Int) * (189330242823522918853 : Int) * (42014005735106899704353353650478506250000 : Int) = (35845940847614151716159702728164822835609 : Int) * 204973182965740422500 * 204973182965740422500 := rfl
  have hBridge6 : (q11EdgeS004G033082P05U * q11EdgeS004G033082P05U) = N3.frac (35845940847614151716159702728164822835609) (42014005735106899704353353650478506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05U ^ 2) = (q11EdgeS004G033082P05U * q11EdgeS004G033082P05U) := pow_two q11EdgeS004G033082P05U
  have hBridge8 : (q11EdgeS004G033082P05U ^ 2) = N3.frac (35845940847614151716159702728164822835609) (42014005735106899704353353650478506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35845940847614151716159702728164822835609 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 42014005735106899704353353650478506250000) * (42014005735106899704353353650478506250000 : Int) = (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P05U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P05LogArgument = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := rfl
  have hInt23 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 = (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 := rfl
  have hBridge26 : ((q11EdgeS004G033082P05U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P05AtanArgument_exact : q11EdgeS004G033082P05U / q11EdgeS004G033082Y = q11EdgeS004G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P05U = N3.frac (189330242823522918853) (204973182965740422500) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189330242823522918853 : Int) * 81989273186296169 * (199808206393750000000 : Int) = (189330242823522918853 : Int) * 204973182965740422500 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P05U / q11EdgeS004G033082Y) = N3.frac (189330242823522918853) (199808206393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P05AtanArgument = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hInt10 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (189330242823522918853 : Int) * 199808206393750000000 = (189330242823522918853 : Int) * 199808206393750000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P05U / q11EdgeS004G033082Y) = q11EdgeS004G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P05LogK : Int := 1
def q11EdgeS004G033082P05LogDown : Rat := ((991445366243 : Rat) / 1099511627776)
def q11EdgeS004G033082P05LogUp : Rat := ((247861341561 : Rat) / 274877906944)
def q11EdgeS004G033082P05LogY : Rat := ((-108066261533 : Rat) / 2090956994019)
theorem q11EdgeS004G033082P05LogK_exact : logRed q11EdgeS004G033082P05LogArgument = q11EdgeS004G033082P05LogK := by
  have hBridge1 : q11EdgeS004G033082P05LogArgument = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := rfl
  have hInt2 : (42014005735106899704353353650478506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9687922764291682728805441132513850148711 : Int) * 75769260189901550096198765228164822835609 + (17471477136823385044150862632716836963017 : Int) * 42014005735106899704353353650478506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P05LogArgument.num = (75769260189901550096198765228164822835609 : Int) ∧ q11EdgeS004G033082P05LogArgument.den = (42014005735106899704353353650478506250000 : Nat) := N3.canonical hInt2 (-9687922764291682728805441132513850148711) (17471477136823385044150862632716836963017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 75769260189901550096198765228164822835609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75769260189901550096198765228164822835609 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75769260189901550096198765228164822835609 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42014005735106899704353353650478506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42014005735106899704353353650478506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42014005735106899704353353650478506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84028011470213799408706707300957012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75769260189901550096198765228164822835609 : Int) * 1 * (84028011470213799408706707300957012500000 : Int) = (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P05LogArgument / pow2z (1 : Int)) = N3.frac (75769260189901550096198765228164822835609) (84028011470213799408706707300957012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (84028011470213799408706707300957012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84028011470213799408706707300957012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (75769260189901550096198765228164822835609 : Int) * 3 ≤ (4 : Int) * 84028011470213799408706707300957012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108804265311150547346230533519333581493173 rfl
  have hBridge42 : (q11EdgeS004G033082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (84028011470213799408706707300957012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84028011470213799408706707300957012499999 rfl
  have hInt45 : (2 : Int) * 84028011470213799408706707300957012500000 ≤ (75769260189901550096198765228164822835609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59251757629277051471182881082580443506827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75769260189901550096198765228164822835609 : Int) - (Nat.log2 42014005735106899704353353650478506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G033082P05LogDown_exact : rdn (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK) = q11EdgeS004G033082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogArgument = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := rfl
  have hInt10 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84028011470213799408706707300957012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75769260189901550096198765228164822835609 : Int) * 1 * (84028011470213799408706707300957012500000 : Int) = (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK) = N3.frac (75769260189901550096198765228164822835609) (84028011470213799408706707300957012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (84028011470213799408706707300957012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991445366243 : Int) * 84028011470213799408706707300957012500000 ≤ (75769260189901550096198765228164822835609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24802983179355483092845114741478608775584 rfl
  have hInt18 : (75769260189901550096198765228164822835609 : Int) * 1099511627776 < ((991445366243 : Int)+1) * 84028011470213799408706707300957012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59225028290858316315861592559478403724415 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK)) = N3.frac (991445366243) 1099511627776 := root129_rdn_cert (991445366243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P05LogDown = N3.frac (991445366243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991445366243 : Int) * 1099511627776 = (991445366243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK)) = q11EdgeS004G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P05LogUp_exact : rup (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK) = q11EdgeS004G033082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogArgument = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := rfl
  have hInt10 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (84028011470213799408706707300957012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75769260189901550096198765228164822835609 : Int) * 1 * (84028011470213799408706707300957012500000 : Int) = (75769260189901550096198765228164822835609 : Int) * 42014005735106899704353353650478506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK) = N3.frac (75769260189901550096198765228164822835609) (84028011470213799408706707300957012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (84028011470213799408706707300957012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991445366244 : Int)-1) * 84028011470213799408706707300957012500000 < (75769260189901550096198765228164822835609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24802983179355483092845114741478608775583 rfl
  have hInt18 : (75769260189901550096198765228164822835609 : Int) * 1099511627776 ≤ (991445366244 : Int) * 84028011470213799408706707300957012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59225028290858316315861592559478403724416 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK)) = N3.frac (991445366244) 1099511627776 := root129_rup_cert (991445366244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P05LogUp = N3.frac (247861341561) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991445366244 : Int) * 274877906944 = (247861341561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P05LogArgument / pow2z q11EdgeS004G033082P05LogK)) = q11EdgeS004G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P05LogY_exact : logCoordinate q11EdgeS004G033082P05LogDown = q11EdgeS004G033082P05LogY := by
  have hBridge1 : q11EdgeS004G033082P05LogDown = N3.frac (991445366243) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((991445366243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108066261533 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P05LogDown - (1 : Rat)) = N3.frac (-108066261533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((991445366243 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090956994019 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P05LogDown + (1 : Rat)) = N3.frac (2090956994019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108066261533 : Int) * 1099511627776 * (2090956994019 : Int) = (-108066261533 : Int) * 1099511627776 * (2090956994019 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P05LogDown - (1 : Rat)) / (q11EdgeS004G033082P05LogDown + (1 : Rat))) = N3.frac (-108066261533) (2090956994019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P05LogDown = ((q11EdgeS004G033082P05LogDown - (1 : Rat)) / (q11EdgeS004G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P05LogDown = N3.frac (-108066261533) (2090956994019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt23 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108066261533 : Int) * 2090956994019 = (-108066261533 : Int) * 2090956994019 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P05LogDown = q11EdgeS004G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P05LogH0 : Rat := ((615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892 : Rat) / 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385)
def q11EdgeS004G033082P05LogH1 : Rat := ((46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163 : Rat) / 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785)
def q11EdgeS004G033082P05LogH2 : Rat := ((6447492763575499752938681134972238916819851969449244380722100924015453404512 : Rat) / 32175946606656436157639486036215997467215092326995327730071321793411610524185)
def q11EdgeS004G033082P05LogH3 : Rat := ((210705744138050193360749838129434625012591730557415 : Rat) / 1471875672432548344601249296914834875176682890602717)
def q11EdgeS004G033082P05LogH4 : Rat := ((5355357501238018357676308 : Rat) / 48093112659206696419495971)
def q11EdgeS004G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P05LogP1 : Rat := ((11678316881718755510089 : Rat) / 4372101150836972401772361)
def q11EdgeS004G033082P05LogP2 : Rat := ((136383085189837277375084878508101298580787921 : Rat) / 19115268473149978501314925933958894482814063514321)
def q11EdgeS004G033082P05LogP3 : Rat := ((1592724886153363859975666139187629601305797862275511914933884834969 : Rat) / 83573887290016717292570093600561032382376863187000851246938498164705481881)
def q11EdgeS004G033082P05LogP4 : Rat := ((18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241 : Rat) / 365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041)
def q11EdgeS004G033082P05LogP5 : Rat := ((217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449 : Rat) / 1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801)
def q11EdgeS004G033082P05LogP6 : Rat := ((2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961 : Rat) / 6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161)
theorem q11EdgeS004G033082P05LogH6_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 6 0 = q11EdgeS004G033082P05LogH6 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P05LogH5_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 5 1 = q11EdgeS004G033082P05LogH5 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4372101150836972401772361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH6)) = q11EdgeS004G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 5 0 q11EdgeS004G033082P05LogH6 q11EdgeS004G033082P05LogH5 q11EdgeS004G033082P05LogH6_exact hBridge32
theorem q11EdgeS004G033082P05LogH4_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 4 2 = q11EdgeS004G033082P05LogH4 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH4 = N3.frac (5355357501238018357676308) (48093112659206696419495971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (1 : Int) * (48093112659206696419495971 : Int) = (11678316881718755510089 : Int) * 4372101150836972401772361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH5) = N3.frac (11678316881718755510089) (48093112659206696419495971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48093112659206696419495971 + (11678316881718755510089 : Int) * 9) * (48093112659206696419495971 : Int) = (5355357501238018357676308 : Int) * 9 * 48093112659206696419495971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH5)) = N3.frac (5355357501238018357676308) (48093112659206696419495971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5355357501238018357676308 : Int) * 48093112659206696419495971 = (5355357501238018357676308 : Int) * 48093112659206696419495971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH5)) = q11EdgeS004G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 4 1 q11EdgeS004G033082P05LogH5 q11EdgeS004G033082P05LogH4 q11EdgeS004G033082P05LogH5_exact hBridge32
theorem q11EdgeS004G033082P05LogH3_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 3 3 = q11EdgeS004G033082P05LogH3 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH3 = N3.frac (210705744138050193360749838129434625012591730557415) (1471875672432548344601249296914834875176682890602717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH4 = N3.frac (5355357501238018357676308) (48093112659206696419495971) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48093112659206696419495971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210267953204649763514464185273547839310954698657531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (5355357501238018357676308 : Int) * (210267953204649763514464185273547839310954698657531 : Int) = (62541561914347120897950407983826528805290271412 : Int) * 4372101150836972401772361 * 48093112659206696419495971 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH4) = N3.frac (62541561914347120897950407983826528805290271412) (210267953204649763514464185273547839310954698657531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210267953204649763514464185273547839310954698657531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1471875672432548344601249296914834875176682890602717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210267953204649763514464185273547839310954698657531 + (62541561914347120897950407983826528805290271412 : Int) * 7) * (1471875672432548344601249296914834875176682890602717 : Int) = (210705744138050193360749838129434625012591730557415 : Int) * 7 * 210267953204649763514464185273547839310954698657531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH4)) = N3.frac (210705744138050193360749838129434625012591730557415) (1471875672432548344601249296914834875176682890602717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471875672432548344601249296914834875176682890602717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1471875672432548344601249296914834875176682890602717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210705744138050193360749838129434625012591730557415 : Int) * 1471875672432548344601249296914834875176682890602717 = (210705744138050193360749838129434625012591730557415 : Int) * 1471875672432548344601249296914834875176682890602717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH4)) = q11EdgeS004G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 3 2 q11EdgeS004G033082P05LogH4 q11EdgeS004G033082P05LogH3 q11EdgeS004G033082P05LogH4_exact hBridge32
theorem q11EdgeS004G033082P05LogH2_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 2 4 = q11EdgeS004G033082P05LogH2 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH2 = N3.frac (6447492763575499752938681134972238916819851969449244380722100924015453404512) (32175946606656436157639486036215997467215092326995327730071321793411610524185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH3 = N3.frac (210705744138050193360749838129434625012591730557415) (1471875672432548344601249296914834875176682890602717) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1471875672432548344601249296914834875176682890602717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6435189321331287231527897207243199493443018465399065546014264358682322104837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (210705744138050193360749838129434625012591730557415 : Int) * (6435189321331287231527897207243199493443018465399065546014264358682322104837 : Int) = (2460688448842504282156785545807884675366700810035766941567313066626259935 : Int) * 4372101150836972401772361 * 1471875672432548344601249296914834875176682890602717 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH3) = N3.frac (2460688448842504282156785545807884675366700810035766941567313066626259935) (6435189321331287231527897207243199493443018465399065546014264358682322104837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6435189321331287231527897207243199493443018465399065546014264358682322104837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32175946606656436157639486036215997467215092326995327730071321793411610524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6435189321331287231527897207243199493443018465399065546014264358682322104837 + (2460688448842504282156785545807884675366700810035766941567313066626259935 : Int) * 5) * (32175946606656436157639486036215997467215092326995327730071321793411610524185 : Int) = (6447492763575499752938681134972238916819851969449244380722100924015453404512 : Int) * 5 * 6435189321331287231527897207243199493443018465399065546014264358682322104837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH3)) = N3.frac (6447492763575499752938681134972238916819851969449244380722100924015453404512) (32175946606656436157639486036215997467215092326995327730071321793411610524185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32175946606656436157639486036215997467215092326995327730071321793411610524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32175946606656436157639486036215997467215092326995327730071321793411610524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6447492763575499752938681134972238916819851969449244380722100924015453404512 : Int) * 32175946606656436157639486036215997467215092326995327730071321793411610524185 = (6447492763575499752938681134972238916819851969449244380722100924015453404512 : Int) * 32175946606656436157639486036215997467215092326995327730071321793411610524185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH3)) = q11EdgeS004G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 2 3 q11EdgeS004G033082P05LogH3 q11EdgeS004G033082P05LogH2 q11EdgeS004G033082P05LogH3_exact hBridge32
theorem q11EdgeS004G033082P05LogH1_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 1 5 = q11EdgeS004G033082P05LogH1 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH1 = N3.frac (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163) (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH2 = N3.frac (6447492763575499752938681134972238916819851969449244380722100924015453404512) (32175946606656436157639486036215997467215092326995327730071321793411610524185) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32175946606656436157639486036215997467215092326995327730071321793411610524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (6447492763575499752938681134972238916819851969449244380722100924015453404512 : Int) * (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) = (75295863585623271632833973860809072444568325130253436468104265079976898366577876608950634214121568 : Int) * 4372101150836972401772361 * 32175946606656436157639486036215997467215092326995327730071321793411610524185 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH2) = N3.frac (75295863585623271632833973860809072444568325130253436468104265079976898366577876608950634214121568) (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 + (75295863585623271632833973860809072444568325130253436468104265079976898366577876608950634214121568 : Int) * 3) * (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) = (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163 : Int) * 3 * 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH2)) = N3.frac (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163) (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163 : Int) * 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 = (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163 : Int) * 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH2)) = q11EdgeS004G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 1 4 q11EdgeS004G033082P05LogH2 q11EdgeS004G033082P05LogH1 q11EdgeS004G033082P05LogH2_exact hBridge32
theorem q11EdgeS004G033082P05LogH0_exact : hsum (q11EdgeS004G033082P05LogY ^ 2) 0 6 = q11EdgeS004G033082P05LogH0 := by
  have hBridge1 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt2 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge6 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge8 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P05LogH0 = N3.frac (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892) (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P05LogH1 = N3.frac (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163) (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785) := rfl
  have hInt19 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11678316881718755510089 : Int) * (46967460259662817101762722118652612733143388288255322450271233627008335971614010918654008278965805163 : Int) * (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) = (548500884041875041184049877071897070213661301086672878694603573550600181367003106615767938525016496862672352902320654789507 : Int) * 4372101150836972401772361 * 140676493188231581490389664434375410982096459889375207041409388085785077219742299126135172934255050785 := rfl
  have hBridge23 : ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH1) = N3.frac (548500884041875041184049877071897070213661301086672878694603573550600181367003106615767938525016496862672352902320654789507) (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 + (548500884041875041184049877071897070213661301086672878694603573550600181367003106615767938525016496862672352902320654789507 : Int) * 1) * (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) = (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892 : Int) * 1 * 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH1)) = N3.frac (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892) (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892 : Int) * 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 = (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892 : Int) * 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P05LogY ^ 2) * q11EdgeS004G033082P05LogH1)) = q11EdgeS004G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 0 5 q11EdgeS004G033082P05LogH1 q11EdgeS004G033082P05LogH0 q11EdgeS004G033082P05LogH1_exact hBridge32
theorem q11EdgeS004G033082P05LogP0_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P05LogP0 := by
  have hBridge1 : q11EdgeS004G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P05LogP1_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P05LogP1 := by
  have hBridge1 : q11EdgeS004G033082P05LogP1 = N3.frac (11678316881718755510089) (4372101150836972401772361) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11678316881718755510089 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 1 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP0 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11678316881718755510089 : Int) * 4372101150836972401772361 = (11678316881718755510089 : Int) * 4372101150836972401772361 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP0 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 0 q11EdgeS004G033082P05LogP0 q11EdgeS004G033082P05LogP1 q11EdgeS004G033082P05LogP0_exact hBridge19
theorem q11EdgeS004G033082P05LogP2_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P05LogP2 := by
  have hBridge1 : q11EdgeS004G033082P05LogP2 = N3.frac (136383085189837277375084878508101298580787921) (19115268473149978501314925933958894482814063514321) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP1 = N3.frac (11678316881718755510089) (4372101150836972401772361) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19115268473149978501314925933958894482814063514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11678316881718755510089 : Int) * (11678316881718755510089 : Int) * (19115268473149978501314925933958894482814063514321 : Int) = (136383085189837277375084878508101298580787921 : Int) * 4372101150836972401772361 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP1 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (136383085189837277375084878508101298580787921) (19115268473149978501314925933958894482814063514321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19115268473149978501314925933958894482814063514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19115268473149978501314925933958894482814063514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136383085189837277375084878508101298580787921 : Int) * 19115268473149978501314925933958894482814063514321 = (136383085189837277375084878508101298580787921 : Int) * 19115268473149978501314925933958894482814063514321 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP1 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 1 q11EdgeS004G033082P05LogP1 q11EdgeS004G033082P05LogP2 q11EdgeS004G033082P05LogP1_exact hBridge19
theorem q11EdgeS004G033082P05LogP3_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P05LogP3 := by
  have hBridge1 : q11EdgeS004G033082P05LogP3 = N3.frac (1592724886153363859975666139187629601305797862275511914933884834969) (83573887290016717292570093600561032382376863187000851246938498164705481881) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP2 = N3.frac (136383085189837277375084878508101298580787921) (19115268473149978501314925933958894482814063514321) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (19115268473149978501314925933958894482814063514321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83573887290016717292570093600561032382376863187000851246938498164705481881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136383085189837277375084878508101298580787921 : Int) * (11678316881718755510089 : Int) * (83573887290016717292570093600561032382376863187000851246938498164705481881 : Int) = (1592724886153363859975666139187629601305797862275511914933884834969 : Int) * 19115268473149978501314925933958894482814063514321 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP2 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (1592724886153363859975666139187629601305797862275511914933884834969) (83573887290016717292570093600561032382376863187000851246938498164705481881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83573887290016717292570093600561032382376863187000851246938498164705481881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83573887290016717292570093600561032382376863187000851246938498164705481881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1592724886153363859975666139187629601305797862275511914933884834969 : Int) * 83573887290016717292570093600561032382376863187000851246938498164705481881 = (1592724886153363859975666139187629601305797862275511914933884834969 : Int) * 83573887290016717292570093600561032382376863187000851246938498164705481881 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP2 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 2 q11EdgeS004G033082P05LogP2 q11EdgeS004G033082P05LogP3 q11EdgeS004G033082P05LogP2_exact hBridge19
theorem q11EdgeS004G033082P05LogP4_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P05LogP4 := by
  have hBridge1 : q11EdgeS004G033082P05LogP4 = N3.frac (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241) (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP3 = N3.frac (1592724886153363859975666139187629601305797862275511914933884834969) (83573887290016717292570093600561032382376863187000851246938498164705481881) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (83573887290016717292570093600561032382376863187000851246938498164705481881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1592724886153363859975666139187629601305797862275511914933884834969 : Int) * (11678316881718755510089 : Int) * (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 : Int) = (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241 : Int) * 83573887290016717292570093600561032382376863187000851246938498164705481881 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP3 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241) (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241 : Int) * 365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 = (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241 : Int) * 365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP3 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 3 q11EdgeS004G033082P05LogP3 q11EdgeS004G033082P05LogP4 q11EdgeS004G033082P05LogP3_exact hBridge19
theorem q11EdgeS004G033082P05LogP5_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P05LogP5 := by
  have hBridge1 : q11EdgeS004G033082P05LogP5 = N3.frac (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449) (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP4 = N3.frac (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241) (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18600345925898412108867747616755018286304168804351168312061984603800273382957525179502241 : Int) * (11678316881718755510089 : Int) * (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 : Int) = (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449 : Int) * 365393488800601510364648479050325742810640155556818719588076332690350849921408569158792656972091041 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP4 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449) (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449 : Int) * 1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 = (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449 : Int) * 1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP4 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 4 q11EdgeS004G033082P05LogP4 q11EdgeS004G033082P05LogP5 q11EdgeS004G033082P05LogP4_exact hBridge19
theorem q11EdgeS004G033082P05LogP6_exact : (q11EdgeS004G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P05LogP6 := by
  have hBridge1 : q11EdgeS004G033082P05LogP6 = N3.frac (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961) (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161) := rfl
  have hBridge2 : q11EdgeS004G033082P05LogP5 = N3.frac (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449) (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801) := rfl
  have hBridge3 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hInt4 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge8 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge10 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge9.trans hBridge8
  have hInt11 : (1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217220733832228102345885992980102020632930932899850910642404335939742034275897974073008861897444515517073609449 : Int) * (11678316881718755510089 : Int) * (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 : Int) = (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961 : Int) * 1597537292893446250070438271379327694195503657066264634638928957284663587067751779623175972386193042511951833907980649517801 * 4372101150836972401772361 := rfl
  have hBridge15 : (q11EdgeS004G033082P05LogP5 * (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961) (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961 : Int) * 6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 = (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961 : Int) * 6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 := rfl
  have hBridge19 : (q11EdgeS004G033082P05LogP5 * (q11EdgeS004G033082P05LogY ^ 2)) = q11EdgeS004G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05LogY ^ 2) 5 q11EdgeS004G033082P05LogP5 q11EdgeS004G033082P05LogP6 q11EdgeS004G033082P05LogP5_exact hBridge19
def q11EdgeS004G033082P05LogPositive : QI := ⟨((324185307663 : Rat) / 549755813888), ((648370615329 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P05LogPositive_exact : logPos q11EdgeS004G033082P05LogArgument q11EdgeS004G033082P05LogK = q11EdgeS004G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P05LogArgument q11EdgeS004G033082P05LogK q11EdgeS004G033082P05LogDown q11EdgeS004G033082P05LogUp q11EdgeS004G033082P05LogY q11EdgeS004G033082P05LogH0 q11EdgeS004G033082P05LogP6 q11EdgeS004G033082P05LogPositive
    q11EdgeS004G033082P05LogDown_exact q11EdgeS004G033082P05LogUp_exact q11EdgeS004G033082P05LogY_exact q11EdgeS004G033082P05LogH0_exact q11EdgeS004G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05LogDown = N3.frac (991445366243) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P05LogUp = N3.frac (247861341561) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G033082P05LogY = N3.frac (-108066261533) (2090956994019) := rfl
  have hBridge7 : q11EdgeS004G033082P05LogH0 = N3.frac (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892) (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385) := rfl
  have hBridge8 : q11EdgeS004G033082P05LogP6 = N3.frac (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961) (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (991445366243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991445366242 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090956994019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090956994018 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108066261533 : Int) * 1 < (0 : Int) * 2090956994019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108066261532 rfl
  have hBridge16 : q11EdgeS004G033082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082P05LogY) = N3.frac (108066261533) (2090956994019) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108066261533) (2090956994019))
  have hInt18 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108066261533 : Int) * (615600358648018681318302784358113059335482569271598557214682252128146081202451438261538517307209337863964128407474870719142892 : Int) * (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) = (-66525629357465385107613489914125947400531006517667358992947316285973680241653172247903424266273931211986907076612574171260259556469973436 : Int) * 2090956994019 * 615051857763976806277118734481041162265268907970511884335987648554595481021084435154922749368684321367101456054572550064353385 := rfl
  have hBridge22 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0) = N3.frac (-66525629357465385107613489914125947400531006517667358992947316285973680241653172247903424266273931211986907076612574171260259556469973436) (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66525629357465385107613489914125947400531006517667358992947316285973680241653172247903424266273931211986907076612574171260259556469973436 : Int) * (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) = (-133051258714930770215226979828251894801062013035334717985894632571947360483306344495806848532547862423973814153225148342520519112939946872 : Int) * 1 * 1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) = N3.frac (-133051258714930770215226979828251894801062013035334717985894632571947360483306344495806848532547862423973814153225148342520519112939946872) (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14604487006130156232260563028626880597495307704681879329509546410792502672299619290368401988970300525265783007522784262022132073529047098414081772025710254699059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108066261533 : Int) * (2536772562972245868816046102169990709054821119258689047445952084063516884821254523063567288472891157784022266103907526317076365230961 : Int) * (14604487006130156232260563028626880597495307704681879329509546410792502672299619290368401988970300525265783007522784262022132073529047098414081772025710254699059 : Int) = (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 2090956994019 * 6984594636764417802350094193463946876288309119586034611784756656343067903303371814927743044956511146403621009022587034064414105248605237652419298161 := rfl
  have hBridge32 : ((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) = N3.frac (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213) (14604487006130156232260563028626880597495307704681879329509546410792502672299619290368401988970300525265783007522784262022132073529047098414081772025710254699059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090956994019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108066261533 : Int) * (-108066261533 : Int) * (4372101150836972401772361 : Int) = (11678316881718755510089 : Int) * 2090956994019 * 2090956994019 := rfl
  have hBridge37 : (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) = N3.frac (11678316881718755510089) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082P05LogY ^ 2) = (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogY) := pow_two q11EdgeS004G033082P05LogY
  have hBridge39 : (q11EdgeS004G033082P05LogY ^ 2) = N3.frac (11678316881718755510089) (4372101150836972401772361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4372101150836972401772361 - (11678316881718755510089 : Int) * 1) * (4372101150836972401772361 : Int) = (4360422833955253646262272 : Int) * 1 * 4372101150836972401772361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2)) = N3.frac (4360422833955253646262272) (4372101150836972401772361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14604487006130156232260563028626880597495307704681879329509546410792502672299619290368401988970300525265783007522784262022132073529047098414081772025710254699059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4372101150836972401772361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14565476969246658766687415005556811882075857978013739117759099996788971021654099346586888054493726964071912555668638503507696522067907679422320096448606076141568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4360422833955253646262272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 4372101150836972401772361 * (14565476969246658766687415005556811882075857978013739117759099996788971021654099346586888054493726964071912555668638503507696522067907679422320096448606076141568 : Int) = (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 14604487006130156232260563028626880597495307704681879329509546410792502672299619290368401988970300525265783007522784262022132073529047098414081772025710254699059 * (4360422833955253646262272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))) = N3.frac (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213) (14565476969246658766687415005556811882075857978013739117759099996788971021654099346586888054493726964071912555668638503507696522067907679422320096448606076141568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14565476969246658766687415005556811882075857978013739117759099996788971021654099346586888054493726964071912555668638503507696522067907679422320096448606076141568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * (7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 : Int) = (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 1 * 14565476969246658766687415005556811882075857978013739117759099996788971021654099346586888054493726964071912555668638503507696522067907679422320096448606076141568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2)))) = N3.frac (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213) (7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G033082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G033082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((247861341561 : Int) * 1099511627776 - (991445366243 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991445366243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (991445366243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (991445366243 : Int) = (1 : Int) * 1099511627776 * (991445366243 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) / q11EdgeS004G033082P05LogDown) = N3.frac (1) (991445366243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-133051258714930770215226979828251894801062013035334717985894632571947360483306344495806848532547862423973814153225148342520519112939946872 : Int) * 7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 - (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315) * (2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840 : Int) = (-290079873293536139787705267226565084108883591002097770566226908845428227055143150643322838130386504087921794749296771613854671984751050966385006054749499874443597 : Int) * 1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 * 7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) = N3.frac (-290079873293536139787705267226565084108883591002097770566226908845428227055143150643322838130386504087921794749296771613854671984751050966385006054749499874443597) (2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-290079873293536139787705267226565084108883591002097770566226908845428227055143150643322838130386504087921794749296771613854671984751050966385006054749499874443597 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840) * (267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000 : Int) = (157680877775641495792012997167083810743640650333222371417433928502564731113912294485699512092641224711770833698824383146725201705656535722702368978427996787108802297918580712003 : Int) * 2803854316579981812587327388569686287299602660767644780168626749381876921668414124217975950490042440583843166966212911925231580498072228288796618566356669657251840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogK : Rat) * L2.lo)) = N3.frac (157680877775641495792012997167083810743640650333222371417433928502564731113912294485699512092641224711770833698824383146725201705656535722702368978427996787108802297918580712003) (267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-133051258714930770215226979828251894801062013035334717985894632571947360483306344495806848532547862423973814153225148342520519112939946872 : Int) * 7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 + (274139527239897433879853647144087454788898410308341273684016903598594417058855129246546642980055112037731318937480191692228254768982059374923213 : Int) * 1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315) * (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) = (-96693291097845309566756430835180332207191763351585861038150323807549163454042459908540567603978994749002233368953500853579696708334482650209611312854593727856529 : Int) * 1286046983675966489636440079350827234595592688494724279563892145445229177204368075291125800590103098578689433150867046902511738904547404315 * 7282738484623329383343707502778405941037928989006869558879549998394485510827049673293444027246863482035956277834319251753848261033953839711160048224303038070784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) = N3.frac (-96693291097845309566756430835180332207191763351585861038150323807549163454042459908540567603978994749002233368953500853579696708334482650209611312854593727856529) (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991445366243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-96693291097845309566756430835180332207191763351585861038150323807549163454042459908540567603978994749002233368953500853579696708334482650209611312854593727856529 : Int) * 991445366243 + (1 : Int) * 934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280) * (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) = (-96693291096902627158477779625080204963129820246197625879482111541008094157887403323953005006991798846272623076104223379800709666117456769659019830449966223687569 : Int) * 934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 * 991445366243 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) / q11EdgeS004G033082P05LogDown)) = N3.frac (-96693291096902627158477779625080204963129820246197625879482111541008094157887403323953005006991798846272623076104223379800709666117456769659019830449966223687569) (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-96693291096902627158477779625080204963129820246197625879482111541008094157887403323953005006991798846272623076104223379800709666117456769659019830449966223687569 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280) * (89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000 : Int) = (52560292591970406507846005371177202554553948824887733221980799580199710346433847695897872160327058477624894416721945054996542523399034169165826501310311159199513797823241346879 : Int) * 934618105526660604195775796189895429099867553589214926722875583127292307222804708072658650163347480194614388988737637308410526832690742762932206188785556552417280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) / q11EdgeS004G033082P05LogDown)) + ((q11EdgeS004G033082P05LogK : Rat) * L2.hi)) = N3.frac (52560292591970406507846005371177202554553948824887733221980799580199710346433847695897872160327058477624894416721945054996542523399034169165826501310311159199513797823241346879) (89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (648370615326 : Int) * 267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000 ≤ (157680877775641495792012997167083810743640650333222371417433928502564731113912294485699512092641224711770833698824383146725201705656535722702368978427996787108802297918580712003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265627453229443511245535800388464639977463668300125452336252078336845757956055502731780473205028795891466759525565698229019365001251434074762141542661990218227975370055591395328 rfl
  have hInt115 : (157680877775641495792012997167083810743640650333222371417433928502564731113912294485699512092641224711770833698824383146725201705656535722702368978427996787108802297918580712003 : Int) * 1099511627776 < ((648370615326 : Int)+1) * 267396384866712743052227724892586353998146310879482725159514117181956951300469791814611048745159381922134701439496318047068746614272330120925580841670672384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1768931637269231806691924504121714020682642579357272823262038845111193344414289082830575540130586030667941913930619818049381613020896046163439299008682165772024629944408604671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogK : Rat) * L2.lo))) = N3.frac (648370615326) 1099511627776 := root129_rdn_cert (648370615326 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((648370615329 : Int)-1) * 89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000 < (52560292591970406507846005371177202554553948824887733221980799580199710346433847695897872160327058477624894416721945054996542523399034169165826501310311159199513797823241346879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9133020864969471273046038381625528626448814681450385854025697540345845381061998227160809175742882594148183210630808949985511902805811458158553829322659008403858831435947311103 rfl
  have hInt119 : (52560292591970406507846005371177202554553948824887733221980799580199710346433847695897872160327058477624894416721945054996542523399034169165826501310311159199513797823241346879 : Int) * 1099511627776 ≤ (648370615329 : Int) * 89132128288904247684075908297528784666048770293160908386504705727318983766823263938203682915053127307378233813165439349022915538090776706975193613890224128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79999107423934776411029869915903256039599955611710522532479008186973138385761265711042873739310244713230050602534630399037403635284965248816639784567565119596141168564052688896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) / q11EdgeS004G033082P05LogDown)) + ((q11EdgeS004G033082P05LogK : Rat) * L2.hi))) = N3.frac (648370615329) 1099511627776 := root129_rup_cert (648370615329 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082P05LogPositive.lo = N3.frac (324185307663) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G033082P05LogPositive.hi = N3.frac (648370615329) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (648370615326 : Int) * 549755813888 = (324185307663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogK : Rat) * L2.lo))) = q11EdgeS004G033082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (648370615329 : Int) * 1099511627776 = (648370615329 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082P05LogY * q11EdgeS004G033082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P05LogY) * q11EdgeS004G033082P05LogP6) / ((1 : Rat) - (q11EdgeS004G033082P05LogY ^ 2))))) + ((q11EdgeS004G033082P05LogUp - q11EdgeS004G033082P05LogDown) / q11EdgeS004G033082P05LogDown)) + ((q11EdgeS004G033082P05LogK : Rat) * L2.hi))) = q11EdgeS004G033082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082P05LogValue : QI := ⟨((324185307663 : Rat) / 549755813888), ((648370615329 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P05LogValue_exact : logI q11EdgeS004G033082P05LogArgument = q11EdgeS004G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P05LogArgument q11EdgeS004G033082P05LogK q11EdgeS004G033082P05LogPositive q11EdgeS004G033082P05LogValue q11EdgeS004G033082P05LogK_exact q11EdgeS004G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05LogArgument = N3.frac (75769260189901550096198765228164822835609) (42014005735106899704353353650478506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42014005735106899704353353650478506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42014005735106899704353353650478506249999 rfl
  have hInt7 : (0 : Int) * 42014005735106899704353353650478506250000 < (75769260189901550096198765228164822835609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75769260189901550096198765228164822835608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P05LogPositive.lo = N3.frac (324185307663) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P05LogPositive.hi = N3.frac (648370615329) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082P05LogValue.lo = N3.frac (324185307663) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P05LogValue.hi = N3.frac (648370615329) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (324185307663 : Int) * 549755813888 = (324185307663 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P05LogPositive.lo = q11EdgeS004G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (648370615329 : Int) * 1099511627776 = (648370615329 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082P05LogPositive.hi = q11EdgeS004G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P05AtanMagnitude : Rat := ((189330242823522918853 : Rat) / 199808206393750000000)
def q11EdgeS004G033082P05AtanReduced : Rat := ((189330242823522918853 : Rat) / 199808206393750000000)
def q11EdgeS004G033082P05AtanRatio : Rat := ((157896352112841675412 : Rat) / 1367223554045568756559)
def q11EdgeS004G033082P05AtanDown : Rat := ((63489571481 : Rat) / 549755813888)
def q11EdgeS004G033082P05AtanUp : Rat := ((126979142963 : Rat) / 1099511627776)
def q11EdgeS004G033082P05AtanIndex : Nat := 3
theorem q11EdgeS004G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P05AtanArgument = q11EdgeS004G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P05AtanArgument = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt5 : (0 : Int) * 199808206393750000000 ≤ (189330242823522918853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189330242823522918853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P05AtanMagnitude = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hInt8 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (189330242823522918853 : Int) * 199808206393750000000 = (189330242823522918853 : Int) * 199808206393750000000 := rfl
  have hBridge11 : q11EdgeS004G033082P05AtanArgument = q11EdgeS004G033082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P05AtanMagnitude = q11EdgeS004G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P05AtanMagnitude = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (189330242823522918853 : Int) * 1 ≤ (1 : Int) * 199808206393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10477963570227081147 rfl
  have hBridge6 : q11EdgeS004G033082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P05AtanReduced = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hInt8 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (189330242823522918853 : Int) * 199808206393750000000 = (189330242823522918853 : Int) * 199808206393750000000 := rfl
  have hBridge11 : q11EdgeS004G033082P05AtanMagnitude = q11EdgeS004G033082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P05AtanIndex_exact : atIdx q11EdgeS004G033082P05AtanReduced = q11EdgeS004G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P05AtanReduced = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt12 : (1 : Int) * 199808206393750000000 ≤ (189330242823522918853 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1314833736194433350824 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt24 : (3 : Int) * 199808206393750000000 ≤ (189330242823522918853 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915217323406933350824 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt36 : (5 : Int) * 199808206393750000000 ≤ (189330242823522918853 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515600910619433350824 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P05AtanIndex]
theorem q11EdgeS004G033082P05AtanRatio_exact : (q11EdgeS004G033082P05AtanReduced - (q11EdgeS004G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P05AtanReduced * ((q11EdgeS004G033082P05AtanIndex : Rat) / 4)) = q11EdgeS004G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P05AtanReduced = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((189330242823522918853 : Int) * 4 - (3 : Int) * 199808206393750000000) * (199808206393750000000 : Int) = (39474088028210418853 : Int) * 199808206393750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P05AtanReduced - ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (39474088028210418853) (199808206393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189330242823522918853 : Int) * (3 : Int) * (799232825575000000000 : Int) = (567990728470568756559 : Int) * 199808206393750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P05AtanReduced * ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (567990728470568756559) (799232825575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 799232825575000000000 + (567990728470568756559 : Int) * 1) * (799232825575000000000 : Int) = (1367223554045568756559 : Int) * 1 * 799232825575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P05AtanReduced * ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1367223554045568756559) (799232825575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (799232825575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1367223554045568756559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1367223554045568756559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39474088028210418853 : Int) * 799232825575000000000 * (1367223554045568756559 : Int) = (157896352112841675412 : Int) * 199808206393750000000 * (1367223554045568756559 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P05AtanReduced - ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P05AtanReduced * ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (157896352112841675412) (1367223554045568756559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P05AtanRatio = N3.frac (157896352112841675412) (1367223554045568756559) := rfl
  have hInt35 : (1367223554045568756559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1367223554045568756559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (157896352112841675412 : Int) * 1367223554045568756559 = (157896352112841675412 : Int) * 1367223554045568756559 := rfl
  have hBridge38 : ((q11EdgeS004G033082P05AtanReduced - ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P05AtanReduced * ((q11EdgeS004G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P05AtanDown_exact : rdn q11EdgeS004G033082P05AtanRatio = q11EdgeS004G033082P05AtanDown := by
  have hBridge1 : q11EdgeS004G033082P05AtanRatio = N3.frac (157896352112841675412) (1367223554045568756559) := rfl
  have hInt2 : 0 < (1367223554045568756559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126979142962 : Int) * 1367223554045568756559 ≤ (157896352112841675412 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1316998763513319255954 rfl
  have hInt4 : (157896352112841675412 : Int) * 1099511627776 < ((126979142962 : Int)+1) * 1367223554045568756559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50224790532249500604 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P05AtanRatio) = N3.frac (126979142962) 1099511627776 := root129_rdn_cert (126979142962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126979142962 : Int) * 549755813888 = (63489571481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P05AtanRatio) = q11EdgeS004G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P05AtanUp_exact : rup q11EdgeS004G033082P05AtanRatio = q11EdgeS004G033082P05AtanUp := by
  have hBridge1 : q11EdgeS004G033082P05AtanRatio = N3.frac (157896352112841675412) (1367223554045568756559) := rfl
  have hInt2 : 0 < (1367223554045568756559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126979142963 : Int)-1) * 1367223554045568756559 < (157896352112841675412 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316998763513319255953 rfl
  have hInt4 : (157896352112841675412 : Int) * 1099511627776 ≤ (126979142963 : Int) * 1367223554045568756559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50224790532249500605 rfl
  have hBridge5 : (rup q11EdgeS004G033082P05AtanRatio) = N3.frac (126979142963) 1099511627776 := root129_rup_cert (126979142963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P05AtanUp = N3.frac (126979142963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126979142963 : Int) * 1099511627776 = (126979142963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P05AtanRatio) = q11EdgeS004G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P05AtanH0 : Rat := ((1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G033082P05AtanH1 : Rat := ((1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G033082P05AtanH2 : Rat := ((2707321678294958955550075054023734569106433303711688495550220438155662531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G033082P05AtanH3 : Rat := ((8950258042593639270113649815892125315266356660319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G033082P05AtanH4 : Rat := ((3288267672758661153641735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P05AtanP1 : Rat := ((4030925686841008533361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082P05AtanP2 : Rat := ((16248361892834656395247380974478020249956321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082P05AtanP3 : Rat := ((65495939322915806819598472524090541272099249479907830148521324881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082P05AtanP4 : Rat := ((264009264200521417995599921175156329891749221725503442492925929652241611607002407855041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082P05AtanP5 : Rat := ((1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082P05AtanP6 : Rat := ((4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082P05AtanH6_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 6 0 = q11EdgeS004G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P05AtanH5_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 5 1 = q11EdgeS004G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4030925686841008533361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH6)) = q11EdgeS004G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 5 0 q11EdgeS004G033082P05AtanH6 q11EdgeS004G033082P05AtanH5 q11EdgeS004G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38ac61abad78baf8 : q11EdgeS004G033082P05AtanH4 = N3.frac (3288267672758661153641735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanH4_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 4 2 = q11EdgeS004G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH4 = N3.frac (3288267672758661153641735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38ac61abad78baf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4030925686841008533361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4030925686841008533361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH5) = N3.frac (-4030925686841008533361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4030925686841008533361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288267672758661153641735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH5)) = N3.frac (3288267672758661153641735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288267672758661153641735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288267672758661153641735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH5)) = q11EdgeS004G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 4 1 q11EdgeS004G033082P05AtanH5 q11EdgeS004G033082P05AtanH4 q11EdgeS004G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a801a0706bdd2e99 : q11EdgeS004G033082P05AtanH3 = N3.frac (8950258042593639270113649815892125315266356660319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanH3_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 3 3 = q11EdgeS004G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH3 = N3.frac (8950258042593639270113649815892125315266356660319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a801a0706bdd2e99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH4 = N3.frac (3288267672758661153641735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38ac61abad78baf8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4030925686841008533361 : Int) * (3288267672758661153641735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13254762627331790895950012362839409836389421335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH4) = N3.frac (-13254762627331790895950012362839409836389421335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13254762627331790895950012362839409836389421335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8950258042593639270113649815892125315266356660319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH4)) = N3.frac (8950258042593639270113649815892125315266356660319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8950258042593639270113649815892125315266356660319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8950258042593639270113649815892125315266356660319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH4)) = q11EdgeS004G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 3 2 q11EdgeS004G033082P05AtanH4 q11EdgeS004G033082P05AtanH3 q11EdgeS004G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a9526a4ce21608ac : q11EdgeS004G033082P05AtanH2 = N3.frac (2707321678294958955550075054023734569106433303711688495550220438155662531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanH2_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 2 4 = q11EdgeS004G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH2 = N3.frac (2707321678294958955550075054023734569106433303711688495550220438155662531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a9526a4ce21608ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH3 = N3.frac (8950258042593639270113649815892125315266356660319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a801a0706bdd2e99
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4030925686841008533361 : Int) * (8950258042593639270113649815892125315266356660319 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-5153975006820860854817653487593502012841169853556916058827830893771737 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH3) = N3.frac (-5153975006820860854817653487593502012841169853556916058827830893771737) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-5153975006820860854817653487593502012841169853556916058827830893771737 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2707321678294958955550075054023734569106433303711688495550220438155662531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH3)) = N3.frac (2707321678294958955550075054023734569106433303711688495550220438155662531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2707321678294958955550075054023734569106433303711688495550220438155662531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2707321678294958955550075054023734569106433303711688495550220438155662531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH3)) = q11EdgeS004G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 2 3 q11EdgeS004G033082P05AtanH3 q11EdgeS004G033082P05AtanH2 q11EdgeS004G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a9f2fab43030c82 : q11EdgeS004G033082P05AtanH1 = N3.frac (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanH1_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 1 5 = q11EdgeS004G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH1 = N3.frac (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a9f2fab43030c82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH2 = N3.frac (2707321678294958955550075054023734569106433303711688495550220438155662531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a9526a4ce21608ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4030925686841008533361 : Int) * (2707321678294958955550075054023734569106433303711688495550220438155662531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-10913012495580659372241814292858970340435237923425441068208413286359422027969211815013571196691 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH2) = N3.frac (-10913012495580659372241814292858970340435237923425441068208413286359422027969211815013571196691) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-10913012495580659372241814292858970340435237923425441068208413286359422027969211815013571196691 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH2)) = N3.frac (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH2)) = q11EdgeS004G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 1 4 q11EdgeS004G033082P05AtanH2 q11EdgeS004G033082P05AtanH1 q11EdgeS004G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7eb9e3618d559ec : q11EdgeS004G033082P05AtanH0 = N3.frac (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanH0_exact : hsum (-q11EdgeS004G033082P05AtanDown ^ 2) 0 6 = q11EdgeS004G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge8 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (-4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P05AtanH0 = N3.frac (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e7eb9e3618d559ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P05AtanH1 = N3.frac (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3a9f2fab43030c82
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4030925686841008533361 : Int) * (1365797381750318417171424519761735166024589161251760914561720748005305635604084267691973711399149 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-5505427749117553399349287681037879574141921610833756550604612173127896545229445359994015582548661230176380187753509789 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH1) = N3.frac (-5505427749117553399349287681037879574141921610833756550604612173127896545229445359994015582548661230176380187753509789) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-5505427749117553399349287681037879574141921610833756550604612173127896545229445359994015582548661230176380187753509789 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH1)) = N3.frac (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P05AtanDown ^ 2)) * q11EdgeS004G033082P05AtanH1)) = q11EdgeS004G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P05AtanDown ^ 2) 0 5 q11EdgeS004G033082P05AtanH1 q11EdgeS004G033082P05AtanH0 q11EdgeS004G033082P05AtanH1_exact hBridge33
theorem q11EdgeS004G033082P05AtanP0_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a1eb78eb7a84c669 : q11EdgeS004G033082P05AtanP1 = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP1_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP1 = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a1eb78eb7a84c669
  have hBridge2 : q11EdgeS004G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP0 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4030925686841008533361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4030925686841008533361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP0 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 0 q11EdgeS004G033082P05AtanP0 q11EdgeS004G033082P05AtanP1 q11EdgeS004G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52b4d27ead36e0e6 : q11EdgeS004G033082P05AtanP2 = N3.frac (16248361892834656395247380974478020249956321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP2_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP2 = N3.frac (16248361892834656395247380974478020249956321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52b4d27ead36e0e6
  have hBridge2 : q11EdgeS004G033082P05AtanP1 = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a1eb78eb7a84c669
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4030925686841008533361 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16248361892834656395247380974478020249956321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP1 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (16248361892834656395247380974478020249956321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16248361892834656395247380974478020249956321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16248361892834656395247380974478020249956321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP1 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 1 q11EdgeS004G033082P05AtanP1 q11EdgeS004G033082P05AtanP2 q11EdgeS004G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71ad3afd802224f6 : q11EdgeS004G033082P05AtanP3 = N3.frac (65495939322915806819598472524090541272099249479907830148521324881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP3_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP3 = N3.frac (65495939322915806819598472524090541272099249479907830148521324881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71ad3afd802224f6
  have hBridge2 : q11EdgeS004G033082P05AtanP2 = N3.frac (16248361892834656395247380974478020249956321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52b4d27ead36e0e6
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16248361892834656395247380974478020249956321 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (65495939322915806819598472524090541272099249479907830148521324881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP2 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (65495939322915806819598472524090541272099249479907830148521324881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65495939322915806819598472524090541272099249479907830148521324881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (65495939322915806819598472524090541272099249479907830148521324881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP2 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 2 q11EdgeS004G033082P05AtanP2 q11EdgeS004G033082P05AtanP3 q11EdgeS004G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9328a40d87fc9615 : q11EdgeS004G033082P05AtanP4 = N3.frac (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP4_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP4 = N3.frac (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9328a40d87fc9615
  have hBridge2 : q11EdgeS004G033082P05AtanP3 = N3.frac (65495939322915806819598472524090541272099249479907830148521324881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71ad3afd802224f6
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65495939322915806819598472524090541272099249479907830148521324881 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP3 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP3 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 3 q11EdgeS004G033082P05AtanP3 q11EdgeS004G033082P05AtanP4 q11EdgeS004G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aff2c66a0a2f5839 : q11EdgeS004G033082P05AtanP5 = N3.frac (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP5_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP5 = N3.frac (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aff2c66a0a2f5839
  have hBridge2 : q11EdgeS004G033082P05AtanP4 = N3.frac (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9328a40d87fc9615
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264009264200521417995599921175156329891749221725503442492925929652241611607002407855041 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP4 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP4 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 4 q11EdgeS004G033082P05AtanP4 q11EdgeS004G033082P05AtanP5 q11EdgeS004G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46fda10c3ed7572f : q11EdgeS004G033082P05AtanP6 = N3.frac (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanP6_exact : (q11EdgeS004G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P05AtanP6 = N3.frac (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46fda10c3ed7572f
  have hBridge2 : q11EdgeS004G033082P05AtanP5 = N3.frac (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aff2c66a0a2f5839
  have hBridge3 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63489571481 : Int) * (63489571481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4030925686841008533361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P05AtanDown ^ 2) = (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanDown) := pow_two q11EdgeS004G033082P05AtanDown
  have hBridge10 : (q11EdgeS004G033082P05AtanDown ^ 2) = N3.frac (4030925686841008533361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1064201724629876082470603637204460477284986969915996564484337851030982001419140921830353020830889577300522801 : Int) * (4030925686841008533361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P05AtanP5 * (q11EdgeS004G033082P05AtanDown ^ 2)) = N3.frac (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P05AtanP5 * (q11EdgeS004G033082P05AtanDown ^ 2)) = q11EdgeS004G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P05AtanDown ^ 2) 5 q11EdgeS004G033082P05AtanP5 q11EdgeS004G033082P05AtanP6 q11EdgeS004G033082P05AtanP5_exact hBridge19
def q11EdgeS004G033082P05AtanSeries : QI := ⟨((310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217 : Rat) / (6435 * 2 ^ 507)), ((310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G033082P05AtanShifted : QI := ⟨((195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Rat) / (613689422607421875 * 2 ^ 507)), ((195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G033082P05AtanPositive : QI := ⟨((195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Rat) / (613689422607421875 * 2 ^ 507)), ((195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G033082P05AtanValue : QI := ⟨((104244506675 : Rat) / 137438953472), ((833956053403 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4a7d12f56a45575f : q11EdgeS004G033082P05AtanSeries.lo = N3.frac (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c70017855e5eadd : q11EdgeS004G033082P05AtanSeries.hi = N3.frac (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanSeries_exact : atser q11EdgeS004G033082P05AtanRatio = q11EdgeS004G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P05AtanRatio q11EdgeS004G033082P05AtanDown q11EdgeS004G033082P05AtanUp q11EdgeS004G033082P05AtanH0 q11EdgeS004G033082P05AtanP6 q11EdgeS004G033082P05AtanSeries
    q11EdgeS004G033082P05AtanDown_exact q11EdgeS004G033082P05AtanUp_exact q11EdgeS004G033082P05AtanH0_exact q11EdgeS004G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05AtanDown = N3.frac (63489571481) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P05AtanUp = N3.frac (126979142963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P05AtanH0 = N3.frac (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e7eb9e3618d559ec
  have hBridge7 : q11EdgeS004G033082P05AtanP6 = N3.frac (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46fda10c3ed7572f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (63489571481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63489571481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (63489571481 : Int) * (1242750128552659548045650702691511805770784218477511593889997322873376569175802186809609939372205466270577594545166421091 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (78901673119766017448301494139690617884439592940454693331285227881467878000517634194964845583499715215404770676032379174897990505771 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) = N3.frac (78901673119766017448301494139690617884439592940454693331285227881467878000517634194964845583499715215404770676032379174897990505771) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63489571481 : Int) * (4289718067791069075459029415814259617981548959298436760860720488492514568674888268644788253416048601072222224790020404407549664161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) = N3.frac (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat)) = N3.frac (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((78901673119766017448301494139690617884439592940454693331285227881467878000517634194964845583499715215404770676032379174897990505771 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) - ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat))) = N3.frac (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((78901673119766017448301494139690617884439592940454693331285227881467878000517634194964845583499715215404770676032379174897990505771 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (272352361898358283839764630982221107834931305590479260340224816539306741641318202181811614813367360090344906184322850681081651858807353392441 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (310005376997290550304071592183450342644914125053189080962412460986871741459164171456252619986494557831429318270113134435014923381358917436241924386240618807 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) + ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat))) = N3.frac (310005376997290550304071592183450342644914125053189080962412460986871741459164171456252619986494557831429318270113134435014923381358917436241924386240618807) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((126979142963 : Int) * 549755813888 - (63489571481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G033082P05AtanUp - q11EdgeS004G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((310005376997290550304071592183450342644914125053189080962412460986871741459164171456252619986494557831429318270113134435014923381358917436241924386240618807 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) + ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P05AtanUp - q11EdgeS004G033082P05AtanDown)) = N3.frac (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P05AtanSeries.lo = N3.frac (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7d12f56a45575f
  have hBridge52 : q11EdgeS004G033082P05AtanSeries.hi = N3.frac (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c70017855e5eadd
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) - ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat))) = q11EdgeS004G033082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanH0) + ((q11EdgeS004G033082P05AtanDown * q11EdgeS004G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P05AtanUp - q11EdgeS004G033082P05AtanDown)) = q11EdgeS004G033082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5192a23484ece2a7 : q11EdgeS004G033082P05AtanShifted.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c2c72b621af3cb7 : q11EdgeS004G033082P05AtanShifted.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanShifted_exact : atanS q11EdgeS004G033082P05AtanReduced = q11EdgeS004G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P05AtanReduced q11EdgeS004G033082P05AtanRatio q11EdgeS004G033082P05AtanIndex q11EdgeS004G033082P05AtanSeries q11EdgeS004G033082P05AtanShifted
    q11EdgeS004G033082P05AtanIndex_exact q11EdgeS004G033082P05AtanRatio_exact q11EdgeS004G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P05AtanSeries.lo = N3.frac (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7d12f56a45575f
  have hBridge9 : q11EdgeS004G033082P05AtanSeries.hi = N3.frac (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c70017855e5eadd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (310005376997020921465792217482448975660241726156432498969877886519134918890790257782027714966334564332764084583623692977892443759184646600901705106382102217 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P05AtanSeries.lo) = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (310005376999742753907743883444307346816510685743800925328629390839872068001545673792593585778178416446323552991110874462085999018362360761864021568362930487 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P05AtanSeries.hi) = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P05AtanShifted.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5192a23484ece2a7
  have hBridge21 : q11EdgeS004G033082P05AtanShifted.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c2c72b621af3cb7
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P05AtanSeries.lo) = q11EdgeS004G033082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P05AtanSeries.hi) = q11EdgeS004G033082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b537905d7b3041e4 : q11EdgeS004G033082P05AtanPositive.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a59000d6b4dd215 : q11EdgeS004G033082P05AtanPositive.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P05AtanPositive_exact : atanP q11EdgeS004G033082P05AtanMagnitude = q11EdgeS004G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P05AtanMagnitude q11EdgeS004G033082P05AtanReduced q11EdgeS004G033082P05AtanShifted q11EdgeS004G033082P05AtanPositive
    q11EdgeS004G033082P05AtanReduced_exact q11EdgeS004G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05AtanMagnitude = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hInt5 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (189330242823522918853 : Int) * 1 ≤ (1 : Int) * 199808206393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10477963570227081147 rfl
  have hBridge8 : q11EdgeS004G033082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P05AtanShifted.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5192a23484ece2a7
  have hBridge10 : q11EdgeS004G033082P05AtanShifted.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c2c72b621af3cb7
  have hBridge11 : q11EdgeS004G033082P05AtanPositive.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b537905d7b3041e4
  have hBridge12 : q11EdgeS004G033082P05AtanPositive.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a59000d6b4dd215
  have hInt13 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G033082P05AtanShifted.lo = q11EdgeS004G033082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G033082P05AtanShifted.hi = q11EdgeS004G033082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G033082P05AtanValue_exact : atanI q11EdgeS004G033082P05AtanArgument = q11EdgeS004G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P05AtanArgument q11EdgeS004G033082P05AtanMagnitude q11EdgeS004G033082P05AtanPositive q11EdgeS004G033082P05AtanValue
    q11EdgeS004G033082P05AtanMagnitude_exact q11EdgeS004G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05AtanArgument = N3.frac (189330242823522918853) (199808206393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199808206393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199808206393749999999 rfl
  have hInt7 : (0 : Int) * 199808206393750000000 ≤ (189330242823522918853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189330242823522918853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P05AtanPositive.lo = N3.frac (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b537905d7b3041e4
  have hBridge10 : q11EdgeS004G033082P05AtanPositive.hi = N3.frac (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a59000d6b4dd215
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (833956053400 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232975602960151805995832300090224449173112528420573032658963602777870426110220639843181755284702305811084197591774763947177188413375580367067460934845641394945929653518336 rfl
  have hInt13 : (195029262490656241925100390202276434702347063356678780923737091762060635688252361373799829641339731670688294195540198146744496731894083735030058182146998519188896936061561 : Int) * 1099511627776 < ((833956053400 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24156581632275842118607100533379073098788003394455311095003437672552193272885814754887617812431400869408427070833256767475070447376037117041048281922358605054070346481663 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P05AtanPositive.lo) = N3.frac (833956053400) 1099511627776 := root129_rdn_cert (833956053400 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((833956053403 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4116051523207345363932868700420063967123066805962508014259098453473880316616996352089983323823703176028173855717833750972498753795371996431671164438690176087212167266303 rfl
  have hInt17 : (195029262490915816094702583303946725200294892000177333554013705764404948424435243057591876598095031663337918096634079965549771466692505865638730184162354883491547925747079 : Int) * 1099511627776 ≤ (833956053403 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253016133069220302750506531923183458304777465009065835739707941996948739066489458245979389773310003504464450806890186963679760106956245487676838052329309823912787832733696 rfl
  have hBridge18 : (rup q11EdgeS004G033082P05AtanPositive.hi) = N3.frac (833956053403) 1099511627776 := root129_rup_cert (833956053403 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P05AtanValue.lo = N3.frac (104244506675) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G033082P05AtanValue.hi = N3.frac (833956053403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833956053400 : Int) * 137438953472 = (104244506675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P05AtanPositive.lo) = q11EdgeS004G033082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (833956053403 : Int) * 1099511627776 = (833956053403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P05AtanPositive.hi) = q11EdgeS004G033082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P05 : EV := ⟨⟨((96786040493 : Rat) / 1099511627776), ((48393020249 : Rat) / 549755813888)⟩, ⟨((324185307663 : Rat) / 1099511627776), ((648370615329 : Rat) / 2199023255552)⟩, ⟨((104244506675 : Rat) / 137438953472), ((833956053403 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082P05AtU_exact : edge q11EdgeS004G033082P05U q11EdgeS004G033082Y = q11EdgeS004G033082P05 := by
  refine q11Edge082_exact q11EdgeS004G033082P05U q11EdgeS004G033082Y q11EdgeS004G033082P05LogArgument q11EdgeS004G033082P05AtanArgument q11EdgeS004G033082P05LogValue q11EdgeS004G033082P05AtanValue q11EdgeS004G033082P05
    q11EdgeS004G033082P05LogArgument_exact q11EdgeS004G033082P05AtanArgument_exact q11EdgeS004G033082P05LogValue_exact q11EdgeS004G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P05U = N3.frac (189330242823522918853) (204973182965740422500) := rfl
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
  have hInt18 : (0 : Int) * 204973182965740422500 ≤ (189330242823522918853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189330242823522918853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P05LogValue.lo = N3.frac (324185307663) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P05LogValue.hi = N3.frac (648370615329) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (324185307663 : Int) * (1099511627776 : Int) = (324185307663 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) = N3.frac (324185307663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (648370615329 : Int) * (2199023255552 : Int) = (648370615329 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) = N3.frac (648370615329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P05AtanValue.lo = N3.frac (104244506675) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G033082P05AtanValue.hi = N3.frac (833956053403) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((324185307663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-775326320113 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-775326320113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (189330242823522918853 : Int) * (-775326320113 : Int) * (225370398053089127184056975360000 : Int) = (-146792720454462751549013200790389 : Int) * 204973182965740422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (-146792720454462751549013200790389) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (352141246957951761225089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (104244506675 : Int) * (352141246957951761225089024 : Int) = (260361348814163119416015625 : Int) * 81989273186296169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.lo) = N3.frac (260361348814163119416015625) (352141246957951761225089024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (352141246957951761225089024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-146792720454462751549013200790389 : Int) * 352141246957951761225089024 + (260361348814163119416015625 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (19838542786601644877236799209611 : Int) * 225370398053089127184056975360000 * 352141246957951761225089024 := rfl
  have hBridge57 : ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.lo)) = N3.frac (19838542786601644877236799209611) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((648370615329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1550652640223 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1550652640223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (204973182965740422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (189330242823522918853 : Int) * (-1550652640223 : Int) * (450740796106178254368113950720000 : Int) = (-293585440908357512369555832824219 : Int) * 204973182965740422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (-293585440908357512369555832824219) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (833956053403 : Int) * (2817129975663614089800712192 : Int) = (2082890790520797763067890625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.hi) = N3.frac (2082890790520797763067890625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450740796106178254368113950720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-293585440908357512369555832824219 : Int) * 2817129975663614089800712192 + (2082890790520797763067890625 : Int) * 450740796106178254368113950720000) * (450740796106178254368113950720000 : Int) = (39677085574970129721306667175781 : Int) * 450740796106178254368113950720000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.hi)) = N3.frac (39677085574970129721306667175781) (450740796106178254368113950720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (96786040493 : Int) * 225370398053089127184056975360000 ≤ (19838542786601644877236799209611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110384934875559306755397581275136 rfl
  have hInt80 : (19838542786601644877236799209611 : Int) * 1099511627776 < ((96786040493 : Int)+1) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114985463177529820428659394084863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.lo))) = N3.frac (96786040493) 1099511627776 := root129_rdn_cert (96786040493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (450740796106178254368113950720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((96786040498 : Int)-1) * 450740796106178254368113950720000 < (39677085574970129721306667175781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360467773278726876227853726253055 rfl
  have hInt84 : (39677085574970129721306667175781 : Int) * 1099511627776 ≤ (96786040498 : Int) * 450740796106178254368113950720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90273022827451378140260224466944 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.hi))) = N3.frac (96786040498) 1099511627776 := root129_rup_cert (96786040498 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P05.g.lo = N3.frac (96786040493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (96786040493 : Int) * 1099511627776 = (96786040493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.lo))) = q11EdgeS004G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P05.g.hi = N3.frac (48393020249) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (96786040498 : Int) * 549755813888 = (48393020249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P05AtanValue.hi))) = q11EdgeS004G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P05.l.lo = N3.frac (324185307663) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (324185307663 : Int) * 1099511627776 = (324185307663 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.lo) = q11EdgeS004G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P05.l.hi = N3.frac (648370615329) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (648370615329 : Int) * 2199023255552 = (648370615329 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P05LogValue.hi) = q11EdgeS004G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P05.a.lo = N3.frac (104244506675) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104244506675 : Int) * 137438953472 = (104244506675 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G033082P05AtanValue.lo = q11EdgeS004G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P05.a.hi = N3.frac (833956053403) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833956053403 : Int) * 1099511627776 = (833956053403 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082P05AtanValue.hi = q11EdgeS004G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P05_exact : edge (q11EdgeS004G033082X - pinnedEdge 5) q11EdgeS004G033082Y = q11EdgeS004G033082P05 := by
  rw [q11EdgeS004G033082P05U_exact]
  exact q11EdgeS004G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
