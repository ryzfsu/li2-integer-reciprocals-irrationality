/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P08U : Rat := ((4788020596942179799 : Rat) / 5495913327066005000)
def q11EdgeS004G015082P08LogArgument : Rat := ((38624174670418508819979639431643680401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082P08AtanArgument : Rat := ((4788020596942179799 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082P08U_exact : q11EdgeS004G015082X - pinnedEdge 8 = q11EdgeS004G015082P08U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (40 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (4788020596942179799 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 8) = N3.frac (4788020596942179799) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P08U = N3.frac (4788020596942179799) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4788020596942179799 : Int) * 5495913327066005000 = (4788020596942179799 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 8) = q11EdgeS004G015082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P08LogArgument_exact : q11EdgeS004G015082P08U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P08LogArgument := by
  have hBridge1 : q11EdgeS004G015082P08U = N3.frac (4788020596942179799) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4788020596942179799 : Int) * (4788020596942179799 : Int) * (30205063298621724447301626660025000000 : Int) = (22925141236742547782381983181643680401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082P08U * q11EdgeS004G015082P08U) = N3.frac (22925141236742547782381983181643680401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08U ^ 2) = (q11EdgeS004G015082P08U * q11EdgeS004G015082P08U) := pow_two q11EdgeS004G015082P08U
  have hBridge8 : (q11EdgeS004G015082P08U ^ 2) = N3.frac (22925141236742547782381983181643680401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22925141236742547782381983181643680401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P08U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P08LogArgument = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 = (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P08U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P08AtanArgument_exact : q11EdgeS004G015082P08U / q11EdgeS004G015082Y = q11EdgeS004G015082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P08U = N3.frac (4788020596942179799) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4788020596942179799 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (4788020596942179799 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P08U / q11EdgeS004G015082Y) = N3.frac (4788020596942179799) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P08AtanArgument = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4788020596942179799 : Int) * 3962200579687500000 = (4788020596942179799 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082P08U / q11EdgeS004G015082Y) = q11EdgeS004G015082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P08LogK : Int := 0
def q11EdgeS004G015082P08LogDown : Rat := ((702990236165 : Rat) / 549755813888)
def q11EdgeS004G015082P08LogUp : Rat := ((1405980472331 : Rat) / 1099511627776)
def q11EdgeS004G015082P08LogY : Rat := ((153234422277 : Rat) / 1252746050053)
theorem q11EdgeS004G015082P08LogK_exact : logRed q11EdgeS004G015082P08LogArgument = q11EdgeS004G015082P08LogK := by
  have hBridge1 : q11EdgeS004G015082P08LogArgument = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11100715748692457455707991787536479601 : Int) * 38624174670418508819979639431643680401 + (-14194838123836259157593564927460789708 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P08LogArgument.num = (38624174670418508819979639431643680401 : Int) ∧ q11EdgeS004G015082P08LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (11100715748692457455707991787536479601) (-14194838123836259157593564927460789708) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 38624174670418508819979639431643680401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38624174670418508819979639431643680401 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38624174670418508819979639431643680401 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38624174670418508819979639431643680401 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P08LogArgument / pow2z (0 : Int)) = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38624174670418508819979639431643680401 : Int) * 3 ≤ (4 : Int) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4947729183231371329267588345168958797 rfl
  have hBridge42 : (q11EdgeS004G015082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt45 : (2 : Int) * 30205063298621724447301626660025000000 ≤ (38624174670418508819979639431643680401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55462397414012077565335664974881041203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 124 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38624174670418508819979639431643680401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G015082P08LogDown_exact : rdn (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK) = q11EdgeS004G015082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogArgument = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38624174670418508819979639431643680401 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK) = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30205063298621724447301626660025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1405980472330 : Int) * 30205063298621724447301626660025000000 ≤ (38624174670418508819979639431643680401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22682971398177057224828691318768418176 rfl
  have hInt18 : (38624174670418508819979639431643680401 : Int) * 1099511627776 < ((1405980472330 : Int)+1) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7522091900444667222472935341256581823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK)) = N3.frac (1405980472330) 1099511627776 := root129_rdn_cert (1405980472330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P08LogDown = N3.frac (702990236165) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1405980472330 : Int) * 549755813888 = (702990236165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK)) = q11EdgeS004G015082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P08LogUp_exact : rup (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK) = q11EdgeS004G015082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G015082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogArgument = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38624174670418508819979639431643680401 : Int) * 1 * (30205063298621724447301626660025000000 : Int) = (38624174670418508819979639431643680401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK) = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30205063298621724447301626660025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1405980472331 : Int)-1) * 30205063298621724447301626660025000000 < (38624174670418508819979639431643680401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22682971398177057224828691318768418175 rfl
  have hInt18 : (38624174670418508819979639431643680401 : Int) * 1099511627776 ≤ (1405980472331 : Int) * 30205063298621724447301626660025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7522091900444667222472935341256581824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK)) = N3.frac (1405980472331) 1099511627776 := root129_rup_cert (1405980472331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P08LogUp = N3.frac (1405980472331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1405980472331 : Int) * 1099511627776 = (1405980472331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P08LogArgument / pow2z q11EdgeS004G015082P08LogK)) = q11EdgeS004G015082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P08LogY_exact : logCoordinate q11EdgeS004G015082P08LogDown = q11EdgeS004G015082P08LogY := by
  have hBridge1 : q11EdgeS004G015082P08LogDown = N3.frac (702990236165) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((702990236165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (153234422277 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P08LogDown - (1 : Rat)) = N3.frac (153234422277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((702990236165 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1252746050053 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P08LogDown + (1 : Rat)) = N3.frac (1252746050053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153234422277 : Int) * 549755813888 * (1252746050053 : Int) = (153234422277 : Int) * 549755813888 * (1252746050053 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P08LogDown - (1 : Rat)) / (q11EdgeS004G015082P08LogDown + (1 : Rat))) = N3.frac (153234422277) (1252746050053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P08LogDown = ((q11EdgeS004G015082P08LogDown - (1 : Rat)) / (q11EdgeS004G015082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P08LogDown = N3.frac (153234422277) (1252746050053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt23 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153234422277 : Int) * 1252746050053 = (153234422277 : Int) * 1252746050053 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P08LogDown = q11EdgeS004G015082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P08LogH0 : Rat := ((3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068 : Rat) / 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865)
def q11EdgeS004G015082P08LogH1 : Rat := ((2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721 : Rat) / 7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955)
def q11EdgeS004G015082P08LogH2 : Rat := ((300842907486267918908112582127519110286254543860672914020730847222143346528 : Rat) / 1488123523836225472523546544340059867080501203366981934237372324977400534665)
def q11EdgeS004G015082P08LogH3 : Rat := ((27411368780686517755068749924509929173386406647111 : Rat) / 189645653470157462802749353337986194781890849367037)
def q11EdgeS004G015082P08LogH4 : Rat := ((17474426418692422979113460 : Rat) / 155367893926415964548978091)
def q11EdgeS004G015082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P08LogP1 : Rat := ((23480788170565953864729 : Rat) / 1569372665923393581302809)
def q11EdgeS004G015082P08LogP2 : Rat := ((551347413110990034523709270688861691230243441 : Rat) / 2462930564547499516918822770623197334829751290481)
def q11EdgeS004G015082P08LogP3 : Rat := ((12946071815648674898890705562772449746732060209898404332001453492489 : Rat) / 3865255906068118110450770245039116537871431697057095933084083960980261129)
def q11EdgeS004G015082P08LogP4 : Rat := ((303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481 : Rat) / 6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361)
def q11EdgeS004G015082P08LogP5 : Rat := ((7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649 : Rat) / 9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049)
def q11EdgeS004G015082P08LogP6 : Rat := ((167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121 : Rat) / 14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641)
theorem q11EdgeS004G015082P08LogH6_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 6 0 = q11EdgeS004G015082P08LogH6 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P08LogH5_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 5 1 = q11EdgeS004G015082P08LogH5 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1569372665923393581302809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH6)) = q11EdgeS004G015082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 5 0 q11EdgeS004G015082P08LogH6 q11EdgeS004G015082P08LogH5 q11EdgeS004G015082P08LogH6_exact hBridge32
theorem q11EdgeS004G015082P08LogH4_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 4 2 = q11EdgeS004G015082P08LogH4 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH4 = N3.frac (17474426418692422979113460) (155367893926415964548978091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17263099325157329394330899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (1 : Int) * (17263099325157329394330899 : Int) = (23480788170565953864729 : Int) * 1569372665923393581302809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH5) = N3.frac (23480788170565953864729) (17263099325157329394330899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17263099325157329394330899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155367893926415964548978091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17263099325157329394330899 + (23480788170565953864729 : Int) * 9) * (155367893926415964548978091 : Int) = (17474426418692422979113460 : Int) * 9 * 17263099325157329394330899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH5)) = N3.frac (17474426418692422979113460) (155367893926415964548978091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155367893926415964548978091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155367893926415964548978091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17474426418692422979113460 : Int) * 155367893926415964548978091 = (17474426418692422979113460 : Int) * 155367893926415964548978091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH5)) = q11EdgeS004G015082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 4 1 q11EdgeS004G015082P08LogH5 q11EdgeS004G015082P08LogH4 q11EdgeS004G015082P08LogH5_exact hBridge32
theorem q11EdgeS004G015082P08LogH3_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 3 3 = q11EdgeS004G015082P08LogH3 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH3 = N3.frac (27411368780686517755068749924509929173386406647111) (189645653470157462802749353337986194781890849367037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH4 = N3.frac (17474426418692422979113460) (155367893926415964548978091) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155367893926415964548978091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27092236210022494686107050476855170683127264195291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (17474426418692422979113460 : Int) * (27092236210022494686107050476855170683127264195291 : Int) = (45590367237717581280242778236394070037020350260 : Int) * 1569372665923393581302809 * 155367893926415964548978091 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH4) = N3.frac (45590367237717581280242778236394070037020350260) (27092236210022494686107050476855170683127264195291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27092236210022494686107050476855170683127264195291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189645653470157462802749353337986194781890849367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27092236210022494686107050476855170683127264195291 + (45590367237717581280242778236394070037020350260 : Int) * 7) * (189645653470157462802749353337986194781890849367037 : Int) = (27411368780686517755068749924509929173386406647111 : Int) * 7 * 27092236210022494686107050476855170683127264195291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH4)) = N3.frac (27411368780686517755068749924509929173386406647111) (189645653470157462802749353337986194781890849367037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189645653470157462802749353337986194781890849367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189645653470157462802749353337986194781890849367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27411368780686517755068749924509929173386406647111 : Int) * 189645653470157462802749353337986194781890849367037 = (27411368780686517755068749924509929173386406647111 : Int) * 189645653470157462802749353337986194781890849367037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH4)) = q11EdgeS004G015082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 3 2 q11EdgeS004G015082P08LogH4 q11EdgeS004G015082P08LogH3 q11EdgeS004G015082P08LogH4_exact hBridge32
theorem q11EdgeS004G015082P08LogH2_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 2 4 = q11EdgeS004G015082P08LogH2 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH2 = N3.frac (300842907486267918908112582127519110286254543860672914020730847222143346528) (1488123523836225472523546544340059867080501203366981934237372324977400534665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH3 = N3.frac (27411368780686517755068749924509929173386406647111) (189645653470157462802749353337986194781890849367037) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189645653470157462802749353337986194781890849367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297624704767245094504709308868011973416100240673396386847474464995480106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (27411368780686517755068749924509929173386406647111 : Int) * (297624704767245094504709308868011973416100240673396386847474464995480106933 : Int) = (643640543804564880680654651901427374030860637455305434651276445332647919 : Int) * 1569372665923393581302809 * 189645653470157462802749353337986194781890849367037 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH3) = N3.frac (643640543804564880680654651901427374030860637455305434651276445332647919) (297624704767245094504709308868011973416100240673396386847474464995480106933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297624704767245094504709308868011973416100240673396386847474464995480106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1488123523836225472523546544340059867080501203366981934237372324977400534665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297624704767245094504709308868011973416100240673396386847474464995480106933 + (643640543804564880680654651901427374030860637455305434651276445332647919 : Int) * 5) * (1488123523836225472523546544340059867080501203366981934237372324977400534665 : Int) = (300842907486267918908112582127519110286254543860672914020730847222143346528 : Int) * 5 * 297624704767245094504709308868011973416100240673396386847474464995480106933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH3)) = N3.frac (300842907486267918908112582127519110286254543860672914020730847222143346528) (1488123523836225472523546544340059867080501203366981934237372324977400534665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1488123523836225472523546544340059867080501203366981934237372324977400534665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1488123523836225472523546544340059867080501203366981934237372324977400534665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300842907486267918908112582127519110286254543860672914020730847222143346528 : Int) * 1488123523836225472523546544340059867080501203366981934237372324977400534665 = (300842907486267918908112582127519110286254543860672914020730847222143346528 : Int) * 1488123523836225472523546544340059867080501203366981934237372324977400534665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH3)) = q11EdgeS004G015082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 2 3 q11EdgeS004G015082P08LogH3 q11EdgeS004G015082P08LogH2 q11EdgeS004G015082P08LogH3_exact hBridge32
theorem q11EdgeS004G015082P08LogH1_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 1 5 = q11EdgeS004G015082P08LogH1 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH1 = N3.frac (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721) (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH2 = N3.frac (300842907486267918908112582127519110286254543860672914020730847222143346528) (1488123523836225472523546544340059867080501203366981934237372324977400534665) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1488123523836225472523546544340059867080501203366981934237372324977400534665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (300842907486267918908112582127519110286254543860672914020730847222143346528 : Int) * (2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985 : Int) = (7064028583302227393916291570650778445944511860663744024361588888012383806609351454714355083810912 : Int) * 1569372665923393581302809 * 1488123523836225472523546544340059867080501203366981934237372324977400534665 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH2) = N3.frac (7064028583302227393916291570650778445944511860663744024361588888012383806609351454714355083810912) (2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985 + (7064028583302227393916291570650778445944511860663744024361588888012383806609351454714355083810912 : Int) * 3) * (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 : Int) = (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721 : Int) * 3 * 2335420381826171903451250808268758769367397711026664620883585942555135309575298032354710663866373985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH2)) = N3.frac (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721) (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721 : Int) * 7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 = (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721 : Int) * 7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH2)) = q11EdgeS004G015082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 1 4 q11EdgeS004G015082P08LogH2 q11EdgeS004G015082P08LogH1 q11EdgeS004G015082P08LogH2_exact hBridge32
theorem q11EdgeS004G015082P08LogH0_exact : hsum (q11EdgeS004G015082P08LogY ^ 2) 0 6 = q11EdgeS004G015082P08LogH0 := by
  have hBridge1 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt2 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge6 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge8 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P08LogH0 = N3.frac (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068) (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P08LogH1 = N3.frac (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721) (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955) := rfl
  have hInt19 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23480788170565953864729 : Int) * (2356612467576078585632999682980711104705231246608655852956670709219172460995126086718853729117806721 : Int) * (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) = (18445039383756209520738299265372281330323463482850483857356024122074602796195922356296604125546987285888788987827333681203 : Int) * 1569372665923393581302809 * 7006261145478515710353752424806276308102193133079993862650757827665405928725894097064131991599121955 := rfl
  have hBridge23 : ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH1) = N3.frac (18445039383756209520738299265372281330323463482850483857356024122074602796195922356296604125546987285888788987827333681203) (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 + (18445039383756209520738299265372281330323463482850483857356024122074602796195922356296604125546987285888788987827333681203 : Int) * 1) * (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) = (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068 : Int) * 1 * 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH1)) = N3.frac (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068) (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068 : Int) * 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 = (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068 : Int) * 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P08LogY ^ 2) * q11EdgeS004G015082P08LogH1)) = q11EdgeS004G015082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 0 5 q11EdgeS004G015082P08LogH1 q11EdgeS004G015082P08LogH0 q11EdgeS004G015082P08LogH1_exact hBridge32
theorem q11EdgeS004G015082P08LogP0_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P08LogP0 := by
  have hBridge1 : q11EdgeS004G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P08LogP1_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P08LogP1 := by
  have hBridge1 : q11EdgeS004G015082P08LogP1 = N3.frac (23480788170565953864729) (1569372665923393581302809) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23480788170565953864729 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP0 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23480788170565953864729 : Int) * 1569372665923393581302809 = (23480788170565953864729 : Int) * 1569372665923393581302809 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP0 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 0 q11EdgeS004G015082P08LogP0 q11EdgeS004G015082P08LogP1 q11EdgeS004G015082P08LogP0_exact hBridge19
theorem q11EdgeS004G015082P08LogP2_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P08LogP2 := by
  have hBridge1 : q11EdgeS004G015082P08LogP2 = N3.frac (551347413110990034523709270688861691230243441) (2462930564547499516918822770623197334829751290481) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP1 = N3.frac (23480788170565953864729) (1569372665923393581302809) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2462930564547499516918822770623197334829751290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23480788170565953864729 : Int) * (23480788170565953864729 : Int) * (2462930564547499516918822770623197334829751290481 : Int) = (551347413110990034523709270688861691230243441 : Int) * 1569372665923393581302809 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP1 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (551347413110990034523709270688861691230243441) (2462930564547499516918822770623197334829751290481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2462930564547499516918822770623197334829751290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2462930564547499516918822770623197334829751290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (551347413110990034523709270688861691230243441 : Int) * 2462930564547499516918822770623197334829751290481 = (551347413110990034523709270688861691230243441 : Int) * 2462930564547499516918822770623197334829751290481 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP1 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 1 q11EdgeS004G015082P08LogP1 q11EdgeS004G015082P08LogP2 q11EdgeS004G015082P08LogP1_exact hBridge19
theorem q11EdgeS004G015082P08LogP3_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P08LogP3 := by
  have hBridge1 : q11EdgeS004G015082P08LogP3 = N3.frac (12946071815648674898890705562772449746732060209898404332001453492489) (3865255906068118110450770245039116537871431697057095933084083960980261129) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP2 = N3.frac (551347413110990034523709270688861691230243441) (2462930564547499516918822770623197334829751290481) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (2462930564547499516918822770623197334829751290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3865255906068118110450770245039116537871431697057095933084083960980261129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (551347413110990034523709270688861691230243441 : Int) * (23480788170565953864729 : Int) * (3865255906068118110450770245039116537871431697057095933084083960980261129 : Int) = (12946071815648674898890705562772449746732060209898404332001453492489 : Int) * 2462930564547499516918822770623197334829751290481 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP2 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (12946071815648674898890705562772449746732060209898404332001453492489) (3865255906068118110450770245039116537871431697057095933084083960980261129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3865255906068118110450770245039116537871431697057095933084083960980261129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3865255906068118110450770245039116537871431697057095933084083960980261129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12946071815648674898890705562772449746732060209898404332001453492489 : Int) * 3865255906068118110450770245039116537871431697057095933084083960980261129 = (12946071815648674898890705562772449746732060209898404332001453492489 : Int) * 3865255906068118110450770245039116537871431697057095933084083960980261129 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP2 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 2 q11EdgeS004G015082P08LogP2 q11EdgeS004G015082P08LogP3 q11EdgeS004G015082P08LogP2_exact hBridge19
theorem q11EdgeS004G015082P08LogP4_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P08LogP4 := by
  have hBridge1 : q11EdgeS004G015082P08LogP4 = N3.frac (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481) (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP3 = N3.frac (12946071815648674898890705562772449746732060209898404332001453492489) (3865255906068118110450770245039116537871431697057095933084083960980261129) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (3865255906068118110450770245039116537871431697057095933084083960980261129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12946071815648674898890705562772449746732060209898404332001453492489 : Int) * (23480788170565953864729 : Int) * (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 : Int) = (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481 : Int) * 3865255906068118110450770245039116537871431697057095933084083960980261129 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP3 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481) (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481 : Int) * 6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 = (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481 : Int) * 6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP3 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 3 q11EdgeS004G015082P08LogP3 q11EdgeS004G015082P08LogP4 q11EdgeS004G015082P08LogP3_exact hBridge19
theorem q11EdgeS004G015082P08LogP5_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P08LogP5 := by
  have hBridge1 : q11EdgeS004G015082P08LogP5 = N3.frac (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649) (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP4 = N3.frac (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481) (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (303983969944180705819174374880415418543214342378480116054576806461387393270849504123520481 : Int) * (23480788170565953864729 : Int) * (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 : Int) = (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649 : Int) * 6066026965782264684288963138360412387967266781887440573723599850792559245650124759362884841211361 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP4 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649) (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649 : Int) * 9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 = (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649 : Int) * 9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP4 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 4 q11EdgeS004G015082P08LogP4 q11EdgeS004G015082P08LogP5 q11EdgeS004G015082P08LogP4_exact hBridge19
theorem q11EdgeS004G015082P08LogP6_exact : (q11EdgeS004G015082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P08LogP6 := by
  have hBridge1 : q11EdgeS004G015082P08LogP6 = N3.frac (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121) (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641) := rfl
  have hBridge2 : q11EdgeS004G015082P08LogP5 = N3.frac (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649) (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049) := rfl
  have hBridge3 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hInt4 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge8 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge10 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge9.trans hBridge8
  have hInt11 : (9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7137783205506994780146693069721120281710639727632477819801857179237092848806689496206802214133149408011135014649 : Int) * (23480788170565953864729 : Int) * (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 : Int) = (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121 : Int) * 9519856910852906901531051123132426017695679704782300242511104648483804428639402468397985732600901581121755807556112013049 * 1569372665923393581302809 := rfl
  have hBridge15 : (q11EdgeS004G015082P08LogP5 * (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121) (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121 : Int) * 14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 = (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121 : Int) * 14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 := rfl
  have hBridge19 : (q11EdgeS004G015082P08LogP5 * (q11EdgeS004G015082P08LogY ^ 2)) = q11EdgeS004G015082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08LogY ^ 2) 5 q11EdgeS004G015082P08LogP5 q11EdgeS004G015082P08LogP6 q11EdgeS004G015082P08LogP5_exact hBridge19
def q11EdgeS004G015082P08LogPositive : QI := ⟨((67583900579 : Rat) / 274877906944), ((67583900581 : Rat) / 274877906944)⟩
theorem q11EdgeS004G015082P08LogPositive_exact : logPos q11EdgeS004G015082P08LogArgument q11EdgeS004G015082P08LogK = q11EdgeS004G015082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P08LogArgument q11EdgeS004G015082P08LogK q11EdgeS004G015082P08LogDown q11EdgeS004G015082P08LogUp q11EdgeS004G015082P08LogY q11EdgeS004G015082P08LogH0 q11EdgeS004G015082P08LogP6 q11EdgeS004G015082P08LogPositive
    q11EdgeS004G015082P08LogDown_exact q11EdgeS004G015082P08LogUp_exact q11EdgeS004G015082P08LogY_exact q11EdgeS004G015082P08LogH0_exact q11EdgeS004G015082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08LogDown = N3.frac (702990236165) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082P08LogUp = N3.frac (1405980472331) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P08LogY = N3.frac (153234422277) (1252746050053) := rfl
  have hBridge7 : q11EdgeS004G015082P08LogH0 = N3.frac (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068) (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865) := rfl
  have hBridge8 : q11EdgeS004G015082P08LogP6 = N3.frac (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121) (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (702990236165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702990236164 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1252746050053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252746050052 rfl
  have hInt15 : (0 : Int) * 1252746050053 ≤ (153234422277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153234422277 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153234422277 : Int) * (3683589950062125366610192981671356298143160149824036077224131313788339307822365872689521111176894096017764774896930458705068 : Int) * (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) = (564452777903133060811259747405890332224992513397374931501845119711541178093410301440899699662986454354494351610212091060315700511999836 : Int) * 1252746050053 * 3665144910678369157089454682405984016812836686341185593366775289666264705026169950333224507051347108731875985909103125023865 := rfl
  have hBridge21 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0) = N3.frac (564452777903133060811259747405890332224992513397374931501845119711541178093410301440899699662986454354494351610212091060315700511999836) (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (564452777903133060811259747405890332224992513397374931501845119711541178093410301440899699662986454354494351610212091060315700511999836 : Int) * (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) = (1128905555806266121622519494811780664449985026794749863003690239423082356186820602881799399325972908708988703220424182120631401023999672 : Int) * 1 * 4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) = N3.frac (1128905555806266121622519494811780664449985026794749863003690239423082356186820602881799399325972908708988703220424182120631401023999672) (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18716280570085534818202870277972297672961108682575563939280931724498685040706818028169001460690985720508951324184756177375193427480061845763034973246420845973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153234422277 : Int) * (167600775455932977876674655227795116934295885353394309068123404553715132505052640492968695699353991123377532412299296237336415579415121 : Int) * (18716280570085534818202870277972297672961108682575563939280931724498685040706818028169001460690985720508951324184756177375193427480061845763034973246420845973 : Int) = (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 1252746050053 * 14940203219394468693455440100744408132535444874522801617240160716359837273276372855205054288029978496634144217707289145981906790081693561028354641 := rfl
  have hBridge31 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) = N3.frac (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517) (18716280570085534818202870277972297672961108682575563939280931724498685040706818028169001460690985720508951324184756177375193427480061845763034973246420845973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1252746050053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (153234422277 : Int) * (153234422277 : Int) * (1569372665923393581302809 : Int) = (23480788170565953864729 : Int) * 1252746050053 * 1252746050053 := rfl
  have hBridge36 : (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) = N3.frac (23480788170565953864729) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082P08LogY ^ 2) = (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogY) := pow_two q11EdgeS004G015082P08LogY
  have hBridge38 : (q11EdgeS004G015082P08LogY ^ 2) = N3.frac (23480788170565953864729) (1569372665923393581302809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1569372665923393581302809 - (23480788170565953864729 : Int) * 1) * (1569372665923393581302809 : Int) = (1545891877752827627438080 : Int) * 1 * 1569372665923393581302809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2)) = N3.frac (1545891877752827627438080) (1569372665923393581302809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18716280570085534818202870277972297672961108682575563939280931724498685040706818028169001460690985720508951324184756177375193427480061845763034973246420845973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1569372665923393581302809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18436249555814951105680898354755884338226598027150310590811683132277108882095819165666842040218261714552475272311750592571423299732434606595056035767789813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1545891877752827627438080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 1569372665923393581302809 * (18436249555814951105680898354755884338226598027150310590811683132277108882095819165666842040218261714552475272311750592571423299732434606595056035767789813760 : Int) = (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 18716280570085534818202870277972297672961108682575563939280931724498685040706818028169001460690985720508951324184756177375193427480061845763034973246420845973 * (1545891877752827627438080 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))) = N3.frac (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517) (18436249555814951105680898354755884338226598027150310590811683132277108882095819165666842040218261714552475272311750592571423299732434606595056035767789813760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18436249555814951105680898354755884338226598027150310590811683132277108882095819165666842040218261714552475272311750592571423299732434606595056035767789813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * (9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 : Int) = (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 1 * 18436249555814951105680898354755884338226598027150310590811683132277108882095819165666842040218261714552475272311750592571423299732434606595056035767789813760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2)))) = N3.frac (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517) (9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G015082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G015082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G015082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1405980472331 : Int) * 549755813888 - (702990236165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1405980472330 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (702990236165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1405980472330 : Int) = (1 : Int) * 1099511627776 * (702990236165 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) / q11EdgeS004G015082P08LogDown) = N3.frac (1) (1405980472330) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1128905555806266121622519494811780664449985026794749863003690239423082356186820602881799399325972908708988703220424182120631401023999672 : Int) * 9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 - (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845) * (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) = (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881 : Int) * 4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 * 9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) = N3.frac (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881) (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881 : Int) * 1 + (0 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) * (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) = (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogK : Rat) * L2.lo)) = N3.frac (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881) (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1128905555806266121622519494811780664449985026794749863003690239423082356186820602881799399325972908708988703220424182120631401023999672 : Int) * 9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 + (25682208000167091136964462947719342575948489359905602931033472133330889343444245149413434566136723311904942408160524828141925518605658279993050517 : Int) * 4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845) * (20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136 : Int) = (4986188369973495927017068426966633751855495454361776736174477921048889112704254310188072551620245463732199243799377429004026534679697282065085566162076483451 : Int) * 4591495809724182462251597415363842071592931901000089548783216781815458017828261581275030192339433136516499547200274026169485500109514845 * 9218124777907475552840449177377942169113299013575155295405841566138554441047909582833421020109130857276237636155875296285711649866217303297528017883894906880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) = N3.frac (4986188369973495927017068426966633751855495454361776736174477921048889112704254310188072551620245463732199243799377429004026534679697282065085566162076483451) (20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1405980472330 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4986188369973495927017068426966633751855495454361776736174477921048889112704254310188072551620245463732199243799377429004026534679697282065085566162076483451 : Int) * 1405980472330 + (1 : Int) * 20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136) * (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) = (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751 : Int) * 20279874511396446216248988190231472772049257829865341649892851445504819770305401082233526244240087886007722799542925651828565629705678067254561639344568795136 * 1405980472330 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) / q11EdgeS004G015082P08LogDown)) = N3.frac (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751) (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751 : Int) * 1 + (0 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) * (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Int) = (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) / q11EdgeS004G015082P08LogDown)) + ((q11EdgeS004G015082P08LogK : Rat) * L2.hi)) = N3.frac (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751) (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (270335602316 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 ≤ (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59087173692166350957520093430362173559700853697681081336025640049502833377659034865936487269838589779278443073970001742421450357975494979982683661031520075776 rfl
  have hInt114 : (24930941849302471059081666129819950574427651735138016914954466340761709176587991985384589364814131758205988306134978412040601127179364048916103348650535305881 : Int) * 1099511627776 < ((270335602316 : Int)+1) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42312198864815880123724847520795190300545435451645626913438617178021265473867970545231143951361849650760170923744626516721377790552895356290124535691323899903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogK : Rat) * L2.lo))) = N3.frac (270335602316) 1099511627776 := root129_rdn_cert (270335602316 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((270335602324 : Int)-1) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 < (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49821891117177246727467320577790446378799170994335681136581032230636438446345900034504618410821034321052506502400316270195726611713029306298134027353127387135 rfl
  have hInt118 : (24930941849939599678395006692385469981394947734486462773497031412988794135577320043534953362667570635351320168903235282783328962512584470672368432145976507751 : Int) * 1099511627776 ≤ (270335602324 : Int) * 101399372556982231081244940951157363860246289149326708249464257227524098851527005411167631221200439430038613997714628259142828148528390336272808196722843975680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51577481439804984353777620373366917481447118154991027112883224996887660405181105376663012810379405108986107495314311988947101536815361029974674169369716588544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) / q11EdgeS004G015082P08LogDown)) + ((q11EdgeS004G015082P08LogK : Rat) * L2.hi))) = N3.frac (270335602324) 1099511627776 := root129_rup_cert (270335602324 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082P08LogPositive.lo = N3.frac (67583900579) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G015082P08LogPositive.hi = N3.frac (67583900581) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (270335602316 : Int) * 274877906944 = (67583900579 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogK : Rat) * L2.lo))) = q11EdgeS004G015082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (270335602324 : Int) * 274877906944 = (67583900581 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P08LogY * q11EdgeS004G015082P08LogP6) / ((1 : Rat) - (q11EdgeS004G015082P08LogY ^ 2))))) + ((q11EdgeS004G015082P08LogUp - q11EdgeS004G015082P08LogDown) / q11EdgeS004G015082P08LogDown)) + ((q11EdgeS004G015082P08LogK : Rat) * L2.hi))) = q11EdgeS004G015082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082P08LogValue : QI := ⟨((67583900579 : Rat) / 274877906944), ((67583900581 : Rat) / 274877906944)⟩
theorem q11EdgeS004G015082P08LogValue_exact : logI q11EdgeS004G015082P08LogArgument = q11EdgeS004G015082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P08LogArgument q11EdgeS004G015082P08LogK q11EdgeS004G015082P08LogPositive q11EdgeS004G015082P08LogValue q11EdgeS004G015082P08LogK_exact q11EdgeS004G015082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08LogArgument = N3.frac (38624174670418508819979639431643680401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (38624174670418508819979639431643680401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38624174670418508819979639431643680400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P08LogPositive.lo = N3.frac (67583900579) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G015082P08LogPositive.hi = N3.frac (67583900581) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G015082P08LogValue.lo = N3.frac (67583900579) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G015082P08LogValue.hi = N3.frac (67583900581) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67583900579 : Int) * 274877906944 = (67583900579 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G015082P08LogPositive.lo = q11EdgeS004G015082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67583900581 : Int) * 274877906944 = (67583900581 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G015082P08LogPositive.hi = q11EdgeS004G015082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P08AtanMagnitude : Rat := ((4788020596942179799 : Rat) / 3962200579687500000)
def q11EdgeS004G015082P08AtanReduced : Rat := ((3962200579687500000 : Rat) / 4788020596942179799)
def q11EdgeS004G015082P08AtanRatio : Rat := ((1484740527923460603 : Rat) / 31038684126831219196)
def q11EdgeS004G015082P08AtanDown : Rat := ((26297659205 : Rat) / 549755813888)
def q11EdgeS004G015082P08AtanUp : Rat := ((52595318411 : Rat) / 1099511627776)
def q11EdgeS004G015082P08AtanIndex : Nat := 3
theorem q11EdgeS004G015082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P08AtanArgument = q11EdgeS004G015082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P08AtanArgument = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (4788020596942179799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4788020596942179799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P08AtanMagnitude = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4788020596942179799 : Int) * 3962200579687500000 = (4788020596942179799 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082P08AtanArgument = q11EdgeS004G015082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P08AtanMagnitude = q11EdgeS004G015082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P08AtanMagnitude = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (4788020596942179799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825820017254679798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (4788020596942179799 : Int) = (3962200579687500000 : Int) * 1 * (4788020596942179799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P08AtanMagnitude) = N3.frac (3962200579687500000) (4788020596942179799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P08AtanReduced = N3.frac (3962200579687500000) (4788020596942179799) := rfl
  have hInt14 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 4788020596942179799 = (3962200579687500000 : Int) * 4788020596942179799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P08AtanMagnitude) = q11EdgeS004G015082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P08AtanIndex_exact : atIdx q11EdgeS004G015082P08AtanReduced = q11EdgeS004G015082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P08AtanReduced = N3.frac (3962200579687500000) (4788020596942179799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4788020596942179799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4788020596942179798 rfl
  have hInt12 : (1 : Int) * 4788020596942179799 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26909584040557820201 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4788020596942179799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4788020596942179798 rfl
  have hInt24 : (3 : Int) * 4788020596942179799 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17333542846673460603 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4788020596942179799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4788020596942179798 rfl
  have hInt36 : (5 : Int) * 4788020596942179799 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7757501652789101005 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G015082P08AtanIndex]
theorem q11EdgeS004G015082P08AtanRatio_exact : (q11EdgeS004G015082P08AtanReduced - (q11EdgeS004G015082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P08AtanReduced * ((q11EdgeS004G015082P08AtanIndex : Rat) / 4)) = q11EdgeS004G015082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P08AtanReduced = N3.frac (3962200579687500000) (4788020596942179799) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G015082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G015082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19152082387768719196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 4 - (3 : Int) * 4788020596942179799) * (19152082387768719196 : Int) = (1484740527923460603 : Int) * 4788020596942179799 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082P08AtanReduced - ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1484740527923460603) (19152082387768719196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (3 : Int) * (4788020596942179799 : Int) = (2971650434765625000 : Int) * 4788020596942179799 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082P08AtanReduced * ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2971650434765625000) (4788020596942179799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4788020596942179799 + (2971650434765625000 : Int) * 1) * (4788020596942179799 : Int) = (7759671031707804799 : Int) * 1 * 4788020596942179799 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P08AtanReduced * ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7759671031707804799) (4788020596942179799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19152082387768719196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4788020596942179799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31038684126831219196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7759671031707804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1484740527923460603 : Int) * 4788020596942179799 * (31038684126831219196 : Int) = (1484740527923460603 : Int) * 19152082387768719196 * (7759671031707804799 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P08AtanReduced - ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P08AtanReduced * ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1484740527923460603) (31038684126831219196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P08AtanRatio = N3.frac (1484740527923460603) (31038684126831219196) := rfl
  have hInt35 : (31038684126831219196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31038684126831219196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1484740527923460603 : Int) * 31038684126831219196 = (1484740527923460603 : Int) * 31038684126831219196 := rfl
  have hBridge38 : ((q11EdgeS004G015082P08AtanReduced - ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P08AtanReduced * ((q11EdgeS004G015082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P08AtanDown_exact : rdn q11EdgeS004G015082P08AtanRatio = q11EdgeS004G015082P08AtanDown := by
  have hBridge1 : q11EdgeS004G015082P08AtanRatio = N3.frac (1484740527923460603) (31038684126831219196) := rfl
  have hInt2 : 0 < (31038684126831219196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52595318410 : Int) * 31038684126831219196 ≤ (1484740527923460603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4020950801412310568 rfl
  have hInt4 : (1484740527923460603 : Int) * 1099511627776 < ((52595318410 : Int)+1) * 31038684126831219196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27017733325418908627 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P08AtanRatio) = N3.frac (52595318410) 1099511627776 := root129_rdn_cert (52595318410 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52595318410 : Int) * 549755813888 = (26297659205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P08AtanRatio) = q11EdgeS004G015082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P08AtanUp_exact : rup q11EdgeS004G015082P08AtanRatio = q11EdgeS004G015082P08AtanUp := by
  have hBridge1 : q11EdgeS004G015082P08AtanRatio = N3.frac (1484740527923460603) (31038684126831219196) := rfl
  have hInt2 : 0 < (31038684126831219196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52595318411 : Int)-1) * 31038684126831219196 < (1484740527923460603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4020950801412310567 rfl
  have hInt4 : (1484740527923460603 : Int) * 1099511627776 ≤ (52595318411 : Int) * 31038684126831219196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27017733325418908628 rfl
  have hBridge5 : (rup q11EdgeS004G015082P08AtanRatio) = N3.frac (52595318411) 1099511627776 := root129_rup_cert (52595318411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P08AtanUp = N3.frac (52595318411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52595318411 : Int) * 1099511627776 = (52595318411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P08AtanRatio) = q11EdgeS004G015082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P08AtanH0 : Rat := ((1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G015082P08AtanH1 : Rat := ((1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G015082P08AtanH2 : Rat := ((19100427080024628088469109657815269257716886149702199194182597592442678637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G015082P08AtanH3 : Rat := ((9026977490320480207895721853888749730773718085839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G015082P08AtanH4 : Rat := ((3318321902023269339353759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G015082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P08AtanP1 : Rat := ((691566879662321232025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G015082P08AtanP2 : Rat := ((478264749045879496092597614341113885600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G015082P08AtanP3 : Rat := ((330752060150142008745044778254465196661369629021215857110015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G015082P08AtanP4 : Rat := ((228737170179918092368050285723413945516514932217832324504132346767056279717000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G015082P08AtanP5 : Rat := ((158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G015082P08AtanP6 : Rat := ((109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G015082P08AtanH6_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 6 0 = q11EdgeS004G015082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P08AtanH5_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 5 1 = q11EdgeS004G015082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-691566879662321232025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH6)) = q11EdgeS004G015082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 5 0 q11EdgeS004G015082P08AtanH6 q11EdgeS004G015082P08AtanH5 q11EdgeS004G015082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_132ead5a9b9e1d74 : q11EdgeS004G015082P08AtanH4 = N3.frac (3318321902023269339353759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanH4_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 4 2 = q11EdgeS004G015082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH4 = N3.frac (3318321902023269339353759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_132ead5a9b9e1d74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-691566879662321232025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-691566879662321232025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH5) = N3.frac (-691566879662321232025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-691566879662321232025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318321902023269339353759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH5)) = N3.frac (3318321902023269339353759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318321902023269339353759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318321902023269339353759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH5)) = q11EdgeS004G015082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 4 1 q11EdgeS004G015082P08AtanH5 q11EdgeS004G015082P08AtanH4 q11EdgeS004G015082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91dec07c150a2ca0 : q11EdgeS004G015082P08AtanH3 = N3.frac (9026977490320480207895721853888749730773718085839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanH3_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 3 3 = q11EdgeS004G015082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH3 = N3.frac (9026977490320480207895721853888749730773718085839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91dec07c150a2ca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH4 = N3.frac (3318321902023269339353759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_132ead5a9b9e1d74
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-691566879662321232025 : Int) * (3318321902023269339353759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2294841523497371212796864077607350478194931975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH4) = N3.frac (-2294841523497371212796864077607350478194931975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2294841523497371212796864077607350478194931975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026977490320480207895721853888749730773718085839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH4)) = N3.frac (9026977490320480207895721853888749730773718085839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026977490320480207895721853888749730773718085839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026977490320480207895721853888749730773718085839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH4)) = q11EdgeS004G015082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 3 2 q11EdgeS004G015082P08AtanH4 q11EdgeS004G015082P08AtanH3 q11EdgeS004G015082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d0340bee3a3ac5e : q11EdgeS004G015082P08AtanH2 = N3.frac (19100427080024628088469109657815269257716886149702199194182597592442678637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanH2_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 2 4 = q11EdgeS004G015082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH2 = N3.frac (19100427080024628088469109657815269257716886149702199194182597592442678637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d0340bee3a3ac5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH3 = N3.frac (9026977490320480207895721853888749730773718085839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91dec07c150a2ca0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-691566879662321232025 : Int) * (9026977490320480207895721853888749730773718085839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6242758655762946060006718483329059295517584230822467345583911185793975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH3) = N3.frac (-6242758655762946060006718483329059295517584230822467345583911185793975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6242758655762946060006718483329059295517584230822467345583911185793975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19100427080024628088469109657815269257716886149702199194182597592442678637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH3)) = N3.frac (19100427080024628088469109657815269257716886149702199194182597592442678637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19100427080024628088469109657815269257716886149702199194182597592442678637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19100427080024628088469109657815269257716886149702199194182597592442678637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH3)) = q11EdgeS004G015082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 2 3 q11EdgeS004G015082P08AtanH3 q11EdgeS004G015082P08AtanH2 q11EdgeS004G015082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc46e68588105321 : q11EdgeS004G015082P08AtanH1 = N3.frac (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanH1_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 1 5 = q11EdgeS004G015082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH1 = N3.frac (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc46e68588105321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH2 = N3.frac (19100427080024628088469109657815269257716886149702199194182597592442678637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d0340bee3a3ac5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-691566879662321232025 : Int) * (19100427080024628088469109657815269257716886149702199194182597592442678637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2641844551190066737224780599372269024764589784955206389894918626052295500326299533409797549985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH2) = N3.frac (-2641844551190066737224780599372269024764589784955206389894918626052295500326299533409797549985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2641844551190066737224780599372269024764589784955206389894918626052295500326299533409797549985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH2)) = N3.frac (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH2)) = q11EdgeS004G015082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 1 4 q11EdgeS004G015082P08AtanH2 q11EdgeS004G015082P08AtanH1 q11EdgeS004G015082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5e435acbeda1d028 : q11EdgeS004G015082P08AtanH0 = N3.frac (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanH0_exact : hsum (-q11EdgeS004G015082P08AtanDown ^ 2) 0 6 = q11EdgeS004G015082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge8 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (-691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P08AtanH0 = N3.frac (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e435acbeda1d028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P08AtanH1 = N3.frac (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc46e68588105321
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-691566879662321232025 : Int) * (1924752707393068640423908087077059521886269569060305691492005907182278785184548571776372398084191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1331095223973429290394766900633696808546358682477682082762350865791717136461534376057743872337210658594214132795416775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH1) = N3.frac (-1331095223973429290394766900633696808546358682477682082762350865791717136461534376057743872337210658594214132795416775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1331095223973429290394766900633696808546358682477682082762350865791717136461534376057743872337210658594214132795416775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH1)) = N3.frac (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P08AtanDown ^ 2)) * q11EdgeS004G015082P08AtanH1)) = q11EdgeS004G015082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P08AtanDown ^ 2) 0 5 q11EdgeS004G015082P08AtanH1 q11EdgeS004G015082P08AtanH0 q11EdgeS004G015082P08AtanH1_exact hBridge33
theorem q11EdgeS004G015082P08AtanP0_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4aa2aa21c4d1ce0c : q11EdgeS004G015082P08AtanP1 = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP1_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP1 = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4aa2aa21c4d1ce0c
  have hBridge2 : q11EdgeS004G015082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP0 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691566879662321232025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (691566879662321232025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP0 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 0 q11EdgeS004G015082P08AtanP0 q11EdgeS004G015082P08AtanP1 q11EdgeS004G015082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1d4c456ca34af7b : q11EdgeS004G015082P08AtanP2 = N3.frac (478264749045879496092597614341113885600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP2_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP2 = N3.frac (478264749045879496092597614341113885600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1d4c456ca34af7b
  have hBridge2 : q11EdgeS004G015082P08AtanP1 = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4aa2aa21c4d1ce0c
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691566879662321232025 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (478264749045879496092597614341113885600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP1 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (478264749045879496092597614341113885600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478264749045879496092597614341113885600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (478264749045879496092597614341113885600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP1 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 1 q11EdgeS004G015082P08AtanP1 q11EdgeS004G015082P08AtanP2 q11EdgeS004G015082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8863dda841852df4 : q11EdgeS004G015082P08AtanP3 = N3.frac (330752060150142008745044778254465196661369629021215857110015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP3_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP3 = N3.frac (330752060150142008745044778254465196661369629021215857110015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8863dda841852df4
  have hBridge2 : q11EdgeS004G015082P08AtanP2 = N3.frac (478264749045879496092597614341113885600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1d4c456ca34af7b
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478264749045879496092597614341113885600625 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (330752060150142008745044778254465196661369629021215857110015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP2 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (330752060150142008745044778254465196661369629021215857110015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330752060150142008745044778254465196661369629021215857110015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (330752060150142008745044778254465196661369629021215857110015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP2 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 2 q11EdgeS004G015082P08AtanP2 q11EdgeS004G015082P08AtanP3 q11EdgeS004G015082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e83f3e961e0f357 : q11EdgeS004G015082P08AtanP4 = N3.frac (228737170179918092368050285723413945516514932217832324504132346767056279717000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP4_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP4 = N3.frac (228737170179918092368050285723413945516514932217832324504132346767056279717000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e83f3e961e0f357
  have hBridge2 : q11EdgeS004G015082P08AtanP3 = N3.frac (330752060150142008745044778254465196661369629021215857110015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8863dda841852df4
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330752060150142008745044778254465196661369629021215857110015625 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (228737170179918092368050285723413945516514932217832324504132346767056279717000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP3 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (228737170179918092368050285723413945516514932217832324504132346767056279717000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228737170179918092368050285723413945516514932217832324504132346767056279717000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (228737170179918092368050285723413945516514932217832324504132346767056279717000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP3 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 3 q11EdgeS004G015082P08AtanP3 q11EdgeS004G015082P08AtanP4 q11EdgeS004G015082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2297df42c105b038 : q11EdgeS004G015082P08AtanP5 = N3.frac (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP5_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP5 = N3.frac (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2297df42c105b038
  have hBridge2 : q11EdgeS004G015082P08AtanP4 = N3.frac (228737170179918092368050285723413945516514932217832324504132346767056279717000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e83f3e961e0f357
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228737170179918092368050285723413945516514932217832324504132346767056279717000390625 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP4 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP4 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 4 q11EdgeS004G015082P08AtanP4 q11EdgeS004G015082P08AtanP5 q11EdgeS004G015082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94ba1a7317d56491 : q11EdgeS004G015082P08AtanP6 = N3.frac (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanP6_exact : (q11EdgeS004G015082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P08AtanP6 = N3.frac (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94ba1a7317d56491
  have hBridge2 : q11EdgeS004G015082P08AtanP5 = N3.frac (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2297df42c105b038
  have hBridge3 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297659205 : Int) * (26297659205 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (691566879662321232025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P08AtanDown ^ 2) = (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanDown) := pow_two q11EdgeS004G015082P08AtanDown
  have hBridge10 : (q11EdgeS004G015082P08AtanDown ^ 2) = N3.frac (691566879662321232025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158187051044115307978081697263594454513417067414347243693462100497085384495648204250988826431156259765625 : Int) * (691566879662321232025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P08AtanP5 * (q11EdgeS004G015082P08AtanDown ^ 2)) = N3.frac (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P08AtanP5 * (q11EdgeS004G015082P08AtanDown ^ 2)) = q11EdgeS004G015082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P08AtanDown ^ 2) 5 q11EdgeS004G015082P08AtanP5 q11EdgeS004G015082P08AtanP6 q11EdgeS004G015082P08AtanP5_exact hBridge19
def q11EdgeS004G015082P08AtanSeries : QI := ⟨((180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695 : Rat) / (9009 * 2 ^ 507)), ((180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G015082P08AtanShifted : QI := ⟨((1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G015082P08AtanPositive : QI := ⟨((1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G015082P08AtanValue : QI := ⟨((241754154357 : Rat) / 274877906944), ((483508308715 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b6e8f8034f72b164 : q11EdgeS004G015082P08AtanSeries.lo = N3.frac (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_155b706ebd43aad8 : q11EdgeS004G015082P08AtanSeries.hi = N3.frac (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanSeries_exact : atser q11EdgeS004G015082P08AtanRatio = q11EdgeS004G015082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P08AtanRatio q11EdgeS004G015082P08AtanDown q11EdgeS004G015082P08AtanUp q11EdgeS004G015082P08AtanH0 q11EdgeS004G015082P08AtanP6 q11EdgeS004G015082P08AtanSeries
    q11EdgeS004G015082P08AtanDown_exact q11EdgeS004G015082P08AtanUp_exact q11EdgeS004G015082P08AtanH0_exact q11EdgeS004G015082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08AtanDown = N3.frac (26297659205) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082P08AtanUp = N3.frac (52595318411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P08AtanH0 = N3.frac (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5e435acbeda1d028
  have hBridge7 : q11EdgeS004G015082P08AtanP6 = N3.frac (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94ba1a7317d56491
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26297659205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26297659205 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G015082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (26297659205 : Int) * (1746226683598514512732605219620935862674350237441205808534080358199314534872982750661387793064318567842461350493292486457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (45921674219951097700088685357395550599772742439039661577095725888009901102692788338736664534352512342674720723656664447233263886685 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) = N3.frac (45921674219951097700088685357395550599772742439039661577095725888009901102692788338736664534352512342674720723656664447233263886685) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26297659205 : Int) * (109396925293563157392465773189812238657278255230356937125872965149770417791044374476589427249361204773818850547634687744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) = N3.frac (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat)) = N3.frac (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((45921674219951097700088685357395550599772742439039661577095725888009901102692788338736664534352512342674720723656664447233263886685 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) - ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat))) = N3.frac (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((45921674219951097700088685357395550599772742439039661577095725888009901102692788338736664534352512342674720723656664447233263886685 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2876883059444968493250841337972508030147230348904935503043819425631504231059353861017749008509841517090107238106524637132000391845703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (180426667344398696869060204299589750925752395746584804583585926805200142483954532633583636994915035874190527277704751995681132358924508479756564195631681945 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) + ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat))) = N3.frac (180426667344398696869060204299589750925752395746584804583585926805200142483954532633583636994915035874190527277704751995681132358924508479756564195631681945) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52595318411 : Int) * 549755813888 - (26297659205 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G015082P08AtanUp - q11EdgeS004G015082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((180426667344398696869060204299589750925752395746584804583585926805200142483954532633583636994915035874190527277704751995681132358924508479756564195631681945 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) + ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P08AtanUp - q11EdgeS004G015082P08AtanDown)) = N3.frac (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G015082P08AtanSeries.lo = N3.frac (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6e8f8034f72b164
  have hBridge52 : q11EdgeS004G015082P08AtanSeries.hi = N3.frac (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155b706ebd43aad8
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) - ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat))) = q11EdgeS004G015082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanH0) + ((q11EdgeS004G015082P08AtanDown * q11EdgeS004G015082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P08AtanUp - q11EdgeS004G015082P08AtanDown)) = q11EdgeS004G015082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a77aaf85b78ba08b : q11EdgeS004G015082P08AtanShifted.lo = N3.frac (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eac66e6697debbce : q11EdgeS004G015082P08AtanShifted.hi = N3.frac (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanShifted_exact : atanS q11EdgeS004G015082P08AtanReduced = q11EdgeS004G015082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P08AtanReduced q11EdgeS004G015082P08AtanRatio q11EdgeS004G015082P08AtanIndex q11EdgeS004G015082P08AtanSeries q11EdgeS004G015082P08AtanShifted
    q11EdgeS004G015082P08AtanIndex_exact q11EdgeS004G015082P08AtanRatio_exact q11EdgeS004G015082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P08AtanSeries.lo = N3.frac (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6e8f8034f72b164
  have hBridge9 : q11EdgeS004G015082P08AtanSeries.hi = N3.frac (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_155b706ebd43aad8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (180426667344398692881700283908863419280086301316688674799524663222959535265220808708318772746650584503590401483064409308792500343281361414804021097487150695 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G015082P08AtanSeries.lo) = N3.frac (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (180426667347831781914201412064789556765987580713441386696289628599400599643288635904460989103272437935042455887101588033580638250729329135627500250602918297 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G015082P08AtanSeries.hi) = N3.frac (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P08AtanShifted.lo = N3.frac (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a77aaf85b78ba08b
  have hBridge21 : q11EdgeS004G015082P08AtanShifted.hi = N3.frac (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eac66e6697debbce
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G015082P08AtanSeries.lo) = q11EdgeS004G015082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G015082P08AtanSeries.hi) = q11EdgeS004G015082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_772f5668e942c745 : q11EdgeS004G015082P08AtanPositive.lo = N3.frac (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ced8bac369318fc0 : q11EdgeS004G015082P08AtanPositive.hi = N3.frac (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P08AtanPositive_exact : atanP q11EdgeS004G015082P08AtanMagnitude = q11EdgeS004G015082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P08AtanMagnitude q11EdgeS004G015082P08AtanReduced q11EdgeS004G015082P08AtanShifted q11EdgeS004G015082P08AtanPositive
    q11EdgeS004G015082P08AtanReduced_exact q11EdgeS004G015082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08AtanMagnitude = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (4788020596942179799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825820017254679798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P08AtanShifted.lo = N3.frac (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a77aaf85b78ba08b
  have hBridge24 : q11EdgeS004G015082P08AtanShifted.hi = N3.frac (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eac66e6697debbce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1244288060563867342627441386752142262341315486005693130091894692860705027212397205608288957287769316582687651150175496226333942385407389877781786936345086906227334503667053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P08AtanShifted.hi) = N3.frac (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1244288060562230318207525307668602876891147482388392690488879799049898887921496944871897408541558504632116206124949389699284402252396987259455647461983586912535779528993427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P08AtanShifted.lo) = N3.frac (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P08AtanPositive.lo = N3.frac (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_772f5668e942c745
  have hBridge46 : q11EdgeS004G015082P08AtanPositive.hi = N3.frac (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ced8bac369318fc0
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P08AtanShifted.hi) = q11EdgeS004G015082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P08AtanShifted.lo) = q11EdgeS004G015082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P08AtanValue_exact : atanI q11EdgeS004G015082P08AtanArgument = q11EdgeS004G015082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P08AtanArgument q11EdgeS004G015082P08AtanMagnitude q11EdgeS004G015082P08AtanPositive q11EdgeS004G015082P08AtanValue
    q11EdgeS004G015082P08AtanMagnitude_exact q11EdgeS004G015082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08AtanArgument = N3.frac (4788020596942179799) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (4788020596942179799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4788020596942179799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P08AtanPositive.lo = N3.frac (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_772f5668e942c745
  have hBridge10 : q11EdgeS004G015082P08AtanPositive.hi = N3.frac (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ced8bac369318fc0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (967016617428 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1650599672766798724818746516833315918812682921734028245329007248829338539717898580201539025766687061021951116609209023464747676664906196317692939030323497478395831204708352 rfl
  have hInt13 : (1583027976845861286519649510204083135233078168038731498556516235688198433991790007844910010937314588628088328585890555337414741142391938174843185229013182642537914487073427 : Int) * 1099511627776 < ((967016617428 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149325619380194811982329287531908737090620800971170160948762034323619795963846601984946585913248885741497256029047121537818135360355126071066625487052502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P08AtanPositive.lo) = N3.frac (967016617428) 1099511627776 := root129_rdn_cert (967016617428 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((967016617430 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1650601775165989393694272763752514540667525140880965789181050105505871679377254966727672513681736655764403567704444919792825366665580054216466809898959546286329696782123007 rfl
  have hInt17 : (1583027976847498310948565215748357488367251550677858061439047648112530565314079114997066351361934126489592201669516341598281523138593621518182153763500989248173267284333933 : Int) * 1099511627776 ≤ (967016617430 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149323516981004143106803040612710115235778581824232617096719177647086656304490215458813097998199290999044804933811225209740445359681268172292754618416453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G015082P08AtanPositive.hi) = N3.frac (967016617430) 1099511627776 := root129_rup_cert (967016617430 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P08AtanValue.lo = N3.frac (241754154357) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G015082P08AtanValue.hi = N3.frac (483508308715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (967016617428 : Int) * 274877906944 = (241754154357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P08AtanPositive.lo) = q11EdgeS004G015082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (967016617430 : Int) * 549755813888 = (483508308715 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P08AtanPositive.hi) = q11EdgeS004G015082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P08 : EV := ⟨⟨((-8936006805 : Rat) / 68719476736), ((-71488054437 : Rat) / 549755813888)⟩, ⟨((67583900579 : Rat) / 549755813888), ((67583900581 : Rat) / 549755813888)⟩, ⟨((241754154357 : Rat) / 274877906944), ((483508308715 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G015082P08AtU_exact : edge q11EdgeS004G015082P08U q11EdgeS004G015082Y = q11EdgeS004G015082P08 := by
  refine q11Edge082_exact q11EdgeS004G015082P08U q11EdgeS004G015082Y q11EdgeS004G015082P08LogArgument q11EdgeS004G015082P08AtanArgument q11EdgeS004G015082P08LogValue q11EdgeS004G015082P08AtanValue q11EdgeS004G015082P08
    q11EdgeS004G015082P08LogArgument_exact q11EdgeS004G015082P08AtanArgument_exact q11EdgeS004G015082P08LogValue_exact q11EdgeS004G015082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P08U = N3.frac (4788020596942179799) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (4788020596942179799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4788020596942179799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P08LogValue.lo = N3.frac (67583900579) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G015082P08LogValue.hi = N3.frac (67583900581) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (67583900579 : Int) * (549755813888 : Int) = (67583900579 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) = N3.frac (67583900579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67583900581 : Int) * (549755813888 : Int) = (67583900581 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) = N3.frac (67583900581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P08AtanValue.lo = N3.frac (241754154357) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G015082P08AtanValue.hi = N3.frac (483508308715) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((67583900579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-482171913309 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) - (1 : Rat)) = N3.frac (-482171913309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4788020596942179799 : Int) * (-482171913309 : Int) * (3021410304179077517871677440000 : Int) = (-2308649052190511148528919044891 : Int) * 5495913327066005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2308649052190511148528919044891) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (241754154357 : Int) * (75535257604476937946791936 : Int) = (47893922526758337691171875 : Int) * 1099182665413201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.lo) = N3.frac (47893922526758337691171875) (75535257604476937946791936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2308649052190511148528919044891 : Int) * 75535257604476937946791936 + (47893922526758337691171875 : Int) * 3021410304179077517871677440000) * (3021410304179077517871677440000 : Int) = (-392892151120177640882044044891 : Int) * 3021410304179077517871677440000 * 75535257604476937946791936 := rfl
  have hBridge57 : ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.lo)) = N3.frac (-392892151120177640882044044891) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67583900581 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-482171913307 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) - (1 : Rat)) = N3.frac (-482171913307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4788020596942179799 : Int) * (-482171913307 : Int) * (3021410304179077517871677440000 : Int) = (-2308649052180935107335034685293 : Int) * 5495913327066005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2308649052180935107335034685293) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (483508308715 : Int) * (151070515208953875893583872 : Int) = (95787845053714785411328125 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.hi) = N3.frac (95787845053714785411328125) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2308649052180935107335034685293 : Int) * 151070515208953875893583872 + (95787845053714785411328125 : Int) * 3021410304179077517871677440000) * (3021410304179077517871677440000 : Int) = (-392892151106639399108472185293 : Int) * 3021410304179077517871677440000 * 151070515208953875893583872 := rfl
  have hBridge77 : ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.hi)) = N3.frac (-392892151106639399108472185293) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3021410304179077517871677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-142976108880 : Int) * 3021410304179077517871677440000 ≤ (-392892151120177640882044044891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2901006488685287321449040707584 rfl
  have hInt80 : (-392892151120177640882044044891 : Int) * 1099511627776 < ((-142976108880 : Int)+1) * 3021410304179077517871677440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120403815493790196422636732415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.lo))) = N3.frac (-142976108880) 1099511627776 := root129_rdn_cert (-142976108880 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3021410304179077517871677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-142976108874 : Int)-1) * 3021410304179077517871677440000 < (-392892151106639399108472185293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2679409217474936296394962501631 rfl
  have hInt84 : (-392892151106639399108472185293 : Int) * 1099511627776 ≤ (-142976108874 : Int) * 3021410304179077517871677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342001086704141221476714938368 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.hi))) = N3.frac (-142976108874) 1099511627776 := root129_rup_cert (-142976108874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P08.g.lo = N3.frac (-8936006805) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-142976108880 : Int) * 68719476736 = (-8936006805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.lo))) = q11EdgeS004G015082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P08.g.hi = N3.frac (-71488054437) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-142976108874 : Int) * 549755813888 = (-71488054437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P08AtanValue.hi))) = q11EdgeS004G015082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P08.l.lo = N3.frac (67583900579) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (67583900579 : Int) * 549755813888 = (67583900579 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.lo) = q11EdgeS004G015082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P08.l.hi = N3.frac (67583900581) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67583900581 : Int) * 549755813888 = (67583900581 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P08LogValue.hi) = q11EdgeS004G015082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P08.a.lo = N3.frac (241754154357) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (241754154357 : Int) * 274877906944 = (241754154357 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G015082P08AtanValue.lo = q11EdgeS004G015082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P08.a.hi = N3.frac (483508308715) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (483508308715 : Int) * 549755813888 = (483508308715 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G015082P08AtanValue.hi = q11EdgeS004G015082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P08_exact : edge (q11EdgeS004G015082X - pinnedEdge 8) q11EdgeS004G015082Y = q11EdgeS004G015082P08 := by
  rw [q11EdgeS004G015082P08U_exact]
  exact q11EdgeS004G015082P08AtU_exact

end Li2Lean.P0.Q11Data
end
