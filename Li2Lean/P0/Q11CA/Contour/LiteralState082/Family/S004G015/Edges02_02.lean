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
def q11EdgeS004G015082P02U : Rat := ((8909955592241683549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082P02LogArgument : Rat := ((95086342089394810879469979203857235401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082P02AtanArgument : Rat := ((8909955592241683549 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082P02U_exact : q11EdgeS004G015082X - pinnedEdge 2 = q11EdgeS004G015082P02U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (16 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (8909955592241683549 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 2) = N3.frac (8909955592241683549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P02U = N3.frac (8909955592241683549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8909955592241683549 : Int) * 5495913327066005000 = (8909955592241683549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 2) = q11EdgeS004G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P02LogArgument_exact : q11EdgeS004G015082P02U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P02LogArgument := by
  have hBridge1 : q11EdgeS004G015082P02U = N3.frac (8909955592241683549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8909955592241683549 : Int) * (8909955592241683549 : Int) * (30205063298621724447301626660025000000 : Int) = (79387308655718849841872322953857235401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082P02U * q11EdgeS004G015082P02U) = N3.frac (79387308655718849841872322953857235401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02U ^ 2) = (q11EdgeS004G015082P02U * q11EdgeS004G015082P02U) := pow_two q11EdgeS004G015082P02U
  have hBridge8 : (q11EdgeS004G015082P02U ^ 2) = N3.frac (79387308655718849841872322953857235401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((79387308655718849841872322953857235401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P02U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P02LogArgument = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 = (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P02U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P02AtanArgument_exact : q11EdgeS004G015082P02U / q11EdgeS004G015082Y = q11EdgeS004G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P02U = N3.frac (8909955592241683549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8909955592241683549 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (8909955592241683549 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P02U / q11EdgeS004G015082Y) = N3.frac (8909955592241683549) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P02AtanArgument = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8909955592241683549 : Int) * 3962200579687500000 = (8909955592241683549 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082P02U / q11EdgeS004G015082Y) = q11EdgeS004G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P02LogK : Int := 2
def q11EdgeS004G015082P02LogDown : Rat := ((216330739271 : Rat) / 274877906944)
def q11EdgeS004G015082P02LogUp : Rat := ((865322957085 : Rat) / 1099511627776)
def q11EdgeS004G015082P02LogY : Rat := ((-58547167673 : Rat) / 491208646215)
theorem q11EdgeS004G015082P02LogK_exact : logRed q11EdgeS004G015082P02LogArgument = q11EdgeS004G015082P02LogK := by
  have hBridge1 : q11EdgeS004G015082P02LogArgument = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (664120128133507220123218428791924601 : Int) * 95086342089394810879469979203857235401 + (-2090667815122138770232143295709658956 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P02LogArgument.num = (95086342089394810879469979203857235401 : Int) ∧ q11EdgeS004G015082P02LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (664120128133507220123218428791924601) (-2090667815122138770232143295709658956) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 95086342089394810879469979203857235401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (95086342089394810879469979203857235401 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 95086342089394810879469979203857235401 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95086342089394810879469979203857235401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P02LogArgument / pow2z (2 : Int)) = N3.frac (95086342089394810879469979203857235401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (95086342089394810879469979203857235401 : Int) * 3 ≤ (4 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198021986509763158518416088948828293797 rfl
  have hBridge42 : (q11EdgeS004G015082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt45 : (2 : Int) * 120820253194486897789206506640100000000 ≤ (95086342089394810879469979203857235401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43618519879210637059996924331371706203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95086342089394810879469979203857235401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G015082P02LogDown_exact : rdn (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK) = q11EdgeS004G015082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogArgument = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95086342089394810879469979203857235401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK) = N3.frac (95086342089394810879469979203857235401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865322957084 : Int) * 120820253194486897789206506640100000000 ≤ (95086342089394810879469979203857235401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85069655763874550813124100200322098176 rfl
  have hInt18 : (95086342089394810879469979203857235401 : Int) * 1099511627776 < ((865322957084 : Int)+1) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35750597430612346976082406439777901823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK)) = N3.frac (865322957084) 1099511627776 := root129_rdn_cert (865322957084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P02LogDown = N3.frac (216330739271) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865322957084 : Int) * 274877906944 = (216330739271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK)) = q11EdgeS004G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P02LogUp_exact : rup (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK) = q11EdgeS004G015082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogArgument = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95086342089394810879469979203857235401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (95086342089394810879469979203857235401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK) = N3.frac (95086342089394810879469979203857235401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865322957085 : Int)-1) * 120820253194486897789206506640100000000 < (95086342089394810879469979203857235401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85069655763874550813124100200322098175 rfl
  have hInt18 : (95086342089394810879469979203857235401 : Int) * 1099511627776 ≤ (865322957085 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35750597430612346976082406439777901824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK)) = N3.frac (865322957085) 1099511627776 := root129_rup_cert (865322957085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P02LogUp = N3.frac (865322957085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865322957085 : Int) * 1099511627776 = (865322957085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P02LogArgument / pow2z q11EdgeS004G015082P02LogK)) = q11EdgeS004G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P02LogY_exact : logCoordinate q11EdgeS004G015082P02LogDown = q11EdgeS004G015082P02LogY := by
  have hBridge1 : q11EdgeS004G015082P02LogDown = N3.frac (216330739271) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216330739271 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58547167673 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P02LogDown - (1 : Rat)) = N3.frac (-58547167673) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216330739271 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491208646215 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P02LogDown + (1 : Rat)) = N3.frac (491208646215) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58547167673 : Int) * 274877906944 * (491208646215 : Int) = (-58547167673 : Int) * 274877906944 * (491208646215 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P02LogDown - (1 : Rat)) / (q11EdgeS004G015082P02LogDown + (1 : Rat))) = N3.frac (-58547167673) (491208646215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P02LogDown = ((q11EdgeS004G015082P02LogDown - (1 : Rat)) / (q11EdgeS004G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P02LogDown = N3.frac (-58547167673) (491208646215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt23 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58547167673 : Int) * 491208646215 = (-58547167673 : Int) * 491208646215 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P02LogDown = q11EdgeS004G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P02LogH0 : Rat := ((3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308 : Rat) / 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625)
def q11EdgeS004G015082P02LogH1 : Rat := ((4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427 : Rat) / 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625)
def q11EdgeS004G015082P02LogH2 : Rat := ((10407128658164117631388581054280770750895574205527221950807863105768288 : Rat) / 51507141227231243632885350454176446673919809945618931870131856995515625)
def q11EdgeS004G015082P02LogH3 : Rat := ((30836487493965900499957089760436539741827871547 : Rat) / 213469307342172597216934651680805596232825085625)
def q11EdgeS004G015082P02LogH4 : Rat := ((99444267143069509563068 : Rat) / 884715091760034457362825)
def q11EdgeS004G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P02LogP1 : Rat := ((3427770842530376234929 : Rat) / 241285934116373033826225)
def q11EdgeS004G015082P02LogP2 : Rat := ((11749612948901405351040035231013461799635041 : Rat) / 58218902002410708331891268640219708063497750625)
def q11EdgeS004G015082P02LogP3 : Rat := ((40274980677261588672829159376442145906438272383479323631876547089 : Rat) / 14047402152881248263514186487502667274705402712441526873672324635140625)
def q11EdgeS004G015082P02LogP4 : Rat := ((138053404448991578672765498040267492990520232874394268862525092384308355990000795071681 : Rat) / 3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625)
def q11EdgeS004G015082P02LogP5 : Rat := ((473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649 : Rat) / 817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625)
def q11EdgeS004G015082P02LogP6 : Rat := ((1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921 : Rat) / 197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625)
theorem q11EdgeS004G015082P02LogH6_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 6 0 = q11EdgeS004G015082P02LogH6 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P02LogH5_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 5 1 = q11EdgeS004G015082P02LogH5 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241285934116373033826225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH6)) = q11EdgeS004G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 5 0 q11EdgeS004G015082P02LogH6 q11EdgeS004G015082P02LogH5 q11EdgeS004G015082P02LogH6_exact hBridge32
theorem q11EdgeS004G015082P02LogH4_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 4 2 = q11EdgeS004G015082P02LogH4 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH4 = N3.frac (99444267143069509563068) (884715091760034457362825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2654145275280103372088475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (1 : Int) * (2654145275280103372088475 : Int) = (3427770842530376234929 : Int) * 241285934116373033826225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH5) = N3.frac (3427770842530376234929) (2654145275280103372088475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2654145275280103372088475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (884715091760034457362825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2654145275280103372088475 + (3427770842530376234929 : Int) * 9) * (884715091760034457362825 : Int) = (99444267143069509563068 : Int) * 9 * 2654145275280103372088475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH5)) = N3.frac (99444267143069509563068) (884715091760034457362825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (884715091760034457362825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (884715091760034457362825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99444267143069509563068 : Int) * 884715091760034457362825 = (99444267143069509563068 : Int) * 884715091760034457362825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH5)) = q11EdgeS004G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 4 1 q11EdgeS004G015082P02LogH5 q11EdgeS004G015082P02LogH4 q11EdgeS004G015082P02LogH5_exact hBridge32
theorem q11EdgeS004G015082P02LogH3_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 3 3 = q11EdgeS004G015082P02LogH3 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH3 = N3.frac (30836487493965900499957089760436539741827871547) (213469307342172597216934651680805596232825085625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH4 = N3.frac (99444267143069509563068) (884715091760034457362825) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884715091760034457362825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (99444267143069509563068 : Int) * (213469307342172597216934651680805596232825085625 : Int) = (340872159369815183252139520321454565710002172 : Int) * 241285934116373033826225 * 884715091760034457362825 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH4) = N3.frac (340872159369815183252139520321454565710002172) (213469307342172597216934651680805596232825085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213469307342172597216934651680805596232825085625 + (340872159369815183252139520321454565710002172 : Int) * 7) * (213469307342172597216934651680805596232825085625 : Int) = (30836487493965900499957089760436539741827871547 : Int) * 7 * 213469307342172597216934651680805596232825085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH4)) = N3.frac (30836487493965900499957089760436539741827871547) (213469307342172597216934651680805596232825085625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30836487493965900499957089760436539741827871547 : Int) * 213469307342172597216934651680805596232825085625 = (30836487493965900499957089760436539741827871547 : Int) * 213469307342172597216934651680805596232825085625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH4)) = q11EdgeS004G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 3 2 q11EdgeS004G015082P02LogH4 q11EdgeS004G015082P02LogH3 q11EdgeS004G015082P02LogH4_exact hBridge32
theorem q11EdgeS004G015082P02LogH2_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 2 4 = q11EdgeS004G015082P02LogH2 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH2 = N3.frac (10407128658164117631388581054280770750895574205527221950807863105768288) (51507141227231243632885350454176446673919809945618931870131856995515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH3 = N3.frac (30836487493965900499957089760436539741827871547) (213469307342172597216934651680805596232825085625) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213469307342172597216934651680805596232825085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (30836487493965900499957089760436539741827871547 : Int) * (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) = (105700412717868904811510963445481416111612216403435576781491706665163 : Int) * 241285934116373033826225 * 213469307342172597216934651680805596232825085625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH3) = N3.frac (105700412717868904811510963445481416111612216403435576781491706665163) (51507141227231243632885350454176446673919809945618931870131856995515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51507141227231243632885350454176446673919809945618931870131856995515625 + (105700412717868904811510963445481416111612216403435576781491706665163 : Int) * 5) * (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) = (10407128658164117631388581054280770750895574205527221950807863105768288 : Int) * 5 * 51507141227231243632885350454176446673919809945618931870131856995515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH3)) = N3.frac (10407128658164117631388581054280770750895574205527221950807863105768288) (51507141227231243632885350454176446673919809945618931870131856995515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10407128658164117631388581054280770750895574205527221950807863105768288 : Int) * 51507141227231243632885350454176446673919809945618931870131856995515625 = (10407128658164117631388581054280770750895574205527221950807863105768288 : Int) * 51507141227231243632885350454176446673919809945618931870131856995515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH3)) = q11EdgeS004G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 2 3 q11EdgeS004G015082P02LogH3 q11EdgeS004G015082P02LogH2 q11EdgeS004G015082P02LogH3_exact hBridge32
theorem q11EdgeS004G015082P02LogH1_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 1 5 = q11EdgeS004G015082P02LogH1 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH1 = N3.frac (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427) (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH2 = N3.frac (10407128658164117631388581054280770750895574205527221950807863105768288) (51507141227231243632885350454176446673919809945618931870131856995515625) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51507141227231243632885350454176446673919809945618931870131856995515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (10407128658164117631388581054280770750895574205527221950807863105768288 : Int) * (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) = (35673252168917241381670662696320586350939471217457709442218609897966496498583929091326131552 : Int) * 241285934116373033826225 * 51507141227231243632885350454176446673919809945618931870131856995515625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH2) = N3.frac (35673252168917241381670662696320586350939471217457709442218609897966496498583929091326131552) (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 + (35673252168917241381670662696320586350939471217457709442218609897966496498583929091326131552 : Int) * 3) * (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) = (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427 : Int) * 3 * 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH2)) = N3.frac (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427) (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427 : Int) * 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 = (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427 : Int) * 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH2)) = q11EdgeS004G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 1 4 q11EdgeS004G015082P02LogH2 q11EdgeS004G015082P02LogH1 q11EdgeS004G015082P02LogH2_exact hBridge32
theorem q11EdgeS004G015082P02LogH0_exact : hsum (q11EdgeS004G015082P02LogY ^ 2) 0 6 = q11EdgeS004G015082P02LogH0 := by
  have hBridge1 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt2 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge6 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge8 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P02LogH0 = N3.frac (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308) (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P02LogH1 = N3.frac (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427) (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625) := rfl
  have hInt19 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3427770842530376234929 : Int) * (4178322813727730288805345553910730313257297497697423749336140928092643057368205337844833553427 : Int) * (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) = (14322333111575394333070061489326913410960873541644905447355153385154749635428783265004539673500223030815300425051683 : Int) * 241285934116373033826225 * 12427948684676439142271024673643229180719074079439898119681766954584029682608864226260522265625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH1) = N3.frac (14322333111575394333070061489326913410960873541644905447355153385154749635428783265004539673500223030815300425051683) (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 + (14322333111575394333070061489326913410960873541644905447355153385154749635428783265004539673500223030815300425051683 : Int) * 1) * (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) = (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308 : Int) * 1 * 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH1)) = N3.frac (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308) (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308 : Int) * 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 = (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308 : Int) * 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P02LogY ^ 2) * q11EdgeS004G015082P02LogH1)) = q11EdgeS004G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 0 5 q11EdgeS004G015082P02LogH1 q11EdgeS004G015082P02LogH0 q11EdgeS004G015082P02LogH1_exact hBridge32
theorem q11EdgeS004G015082P02LogP0_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P02LogP0 := by
  have hBridge1 : q11EdgeS004G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P02LogP1_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P02LogP1 := by
  have hBridge1 : q11EdgeS004G015082P02LogP1 = N3.frac (3427770842530376234929) (241285934116373033826225) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3427770842530376234929 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 1 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP0 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3427770842530376234929 : Int) * 241285934116373033826225 = (3427770842530376234929 : Int) * 241285934116373033826225 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP0 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 0 q11EdgeS004G015082P02LogP0 q11EdgeS004G015082P02LogP1 q11EdgeS004G015082P02LogP0_exact hBridge19
theorem q11EdgeS004G015082P02LogP2_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P02LogP2 := by
  have hBridge1 : q11EdgeS004G015082P02LogP2 = N3.frac (11749612948901405351040035231013461799635041) (58218902002410708331891268640219708063497750625) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP1 = N3.frac (3427770842530376234929) (241285934116373033826225) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58218902002410708331891268640219708063497750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3427770842530376234929 : Int) * (3427770842530376234929 : Int) * (58218902002410708331891268640219708063497750625 : Int) = (11749612948901405351040035231013461799635041 : Int) * 241285934116373033826225 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP1 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (11749612948901405351040035231013461799635041) (58218902002410708331891268640219708063497750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58218902002410708331891268640219708063497750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58218902002410708331891268640219708063497750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11749612948901405351040035231013461799635041 : Int) * 58218902002410708331891268640219708063497750625 = (11749612948901405351040035231013461799635041 : Int) * 58218902002410708331891268640219708063497750625 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP1 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 1 q11EdgeS004G015082P02LogP1 q11EdgeS004G015082P02LogP2 q11EdgeS004G015082P02LogP1_exact hBridge19
theorem q11EdgeS004G015082P02LogP3_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P02LogP3 := by
  have hBridge1 : q11EdgeS004G015082P02LogP3 = N3.frac (40274980677261588672829159376442145906438272383479323631876547089) (14047402152881248263514186487502667274705402712441526873672324635140625) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP2 = N3.frac (11749612948901405351040035231013461799635041) (58218902002410708331891268640219708063497750625) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (58218902002410708331891268640219708063497750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14047402152881248263514186487502667274705402712441526873672324635140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11749612948901405351040035231013461799635041 : Int) * (3427770842530376234929 : Int) * (14047402152881248263514186487502667274705402712441526873672324635140625 : Int) = (40274980677261588672829159376442145906438272383479323631876547089 : Int) * 58218902002410708331891268640219708063497750625 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP2 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (40274980677261588672829159376442145906438272383479323631876547089) (14047402152881248263514186487502667274705402712441526873672324635140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14047402152881248263514186487502667274705402712441526873672324635140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14047402152881248263514186487502667274705402712441526873672324635140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40274980677261588672829159376442145906438272383479323631876547089 : Int) * 14047402152881248263514186487502667274705402712441526873672324635140625 = (40274980677261588672829159376442145906438272383479323631876547089 : Int) * 14047402152881248263514186487502667274705402712441526873672324635140625 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP2 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 2 q11EdgeS004G015082P02LogP2 q11EdgeS004G015082P02LogP3 q11EdgeS004G015082P02LogP2_exact hBridge19
theorem q11EdgeS004G015082P02LogP4_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P02LogP4 := by
  have hBridge1 : q11EdgeS004G015082P02LogP4 = N3.frac (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681) (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP3 = N3.frac (40274980677261588672829159376442145906438272383479323631876547089) (14047402152881248263514186487502667274705402712441526873672324635140625) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (14047402152881248263514186487502667274705402712441526873672324635140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40274980677261588672829159376442145906438272383479323631876547089 : Int) * (3427770842530376234929 : Int) * (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 : Int) = (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681 : Int) * 14047402152881248263514186487502667274705402712441526873672324635140625 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP3 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681) (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681 : Int) * 3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 = (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681 : Int) * 3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP3 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 3 q11EdgeS004G015082P02LogP3 q11EdgeS004G015082P02LogP4 q11EdgeS004G015082P02LogP3_exact hBridge19
theorem q11EdgeS004G015082P02LogP5_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P02LogP5 := by
  have hBridge1 : q11EdgeS004G015082P02LogP5 = N3.frac (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649) (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP4 = N3.frac (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681) (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138053404448991578672765498040267492990520232874394268862525092384308355990000795071681 : Int) * (3427770842530376234929 : Int) * (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 : Int) = (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649 : Int) * 3389440550366301584255734001902698867468838385301790396276845533068371731620599334434687890625 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP4 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649) (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649 : Int) * 817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 = (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649 : Int) * 817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP4 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 4 q11EdgeS004G015082P02LogP4 q11EdgeS004G015082P02LogP5 q11EdgeS004G015082P02LogP4_exact hBridge19
theorem q11EdgeS004G015082P02LogP6_exact : (q11EdgeS004G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P02LogP6 := by
  have hBridge1 : q11EdgeS004G015082P02LogP6 = N3.frac (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921) (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625) := rfl
  have hBridge2 : q11EdgeS004G015082P02LogP5 = N3.frac (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649) (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625) := rfl
  have hBridge3 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hInt4 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge8 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge10 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge9.trans hBridge8
  have hInt11 : (817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473215434482306654548841245013326314156075237622240543019789541859090239002058126273255857787236667450945649 : Int) * (3427770842530376234929 : Int) * (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 : Int) = (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921 : Int) * 817824329327046599702580768583592813252299549507665495296721760661110151642778559388418613472118624083703518056640625 * 241285934116373033826225 := rfl
  have hBridge15 : (q11EdgeS004G015082P02LogP5 * (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921) (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921 : Int) * 197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 = (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921 : Int) * 197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 := rfl
  have hBridge19 : (q11EdgeS004G015082P02LogP5 * (q11EdgeS004G015082P02LogY ^ 2)) = q11EdgeS004G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02LogY ^ 2) 5 q11EdgeS004G015082P02LogP5 q11EdgeS004G015082P02LogP6 q11EdgeS004G015082P02LogP5_exact hBridge19
def q11EdgeS004G015082P02LogPositive : QI := ⟨((1260893297643 : Rat) / 1099511627776), ((1260893297649 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P02LogPositive_exact : logPos q11EdgeS004G015082P02LogArgument q11EdgeS004G015082P02LogK = q11EdgeS004G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P02LogArgument q11EdgeS004G015082P02LogK q11EdgeS004G015082P02LogDown q11EdgeS004G015082P02LogUp q11EdgeS004G015082P02LogY q11EdgeS004G015082P02LogH0 q11EdgeS004G015082P02LogP6 q11EdgeS004G015082P02LogPositive
    q11EdgeS004G015082P02LogDown_exact q11EdgeS004G015082P02LogUp_exact q11EdgeS004G015082P02LogY_exact q11EdgeS004G015082P02LogH0_exact q11EdgeS004G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02LogDown = N3.frac (216330739271) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G015082P02LogUp = N3.frac (865322957085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P02LogY = N3.frac (-58547167673) (491208646215) := rfl
  have hBridge7 : q11EdgeS004G015082P02LogH0 = N3.frac (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308) (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625) := rfl
  have hBridge8 : q11EdgeS004G015082P02LogP6 = N3.frac (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921) (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216330739271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216330739270 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491208646215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491208646214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58547167673 : Int) * 1 < (0 : Int) * 491208646215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58547167672 rfl
  have hBridge16 : q11EdgeS004G015082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082P02LogY) = N3.frac (58547167673) (491208646215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58547167673) (491208646215))
  have hInt18 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58547167673 : Int) * (3013011540644079593242532879629167228669392555069751721535334942475891972325616834355872789071268511337728199966067308 : Int) * (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) = (-176403291870772982360328210258864379798263658604726640251209659871351857063982564554184751134013719480095074454313815591879734284 : Int) * 491208646215 * 2998689207532504198909462818139840315258431681528106816087979789090737222690188051090868249397768288306912899541015625 := rfl
  have hBridge22 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0) = N3.frac (-176403291870772982360328210258864379798263658604726640251209659871351857063982564554184751134013719480095074454313815591879734284) (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-176403291870772982360328210258864379798263658604726640251209659871351857063982564554184751134013719480095074454313815591879734284 : Int) * (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) = (-352806583741545964720656420517728759596527317209453280502419319742703714127965129108369502268027438960190148908627631183759468568 : Int) * 1 * 1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) = N3.frac (-352806583741545964720656420517728759596527317209453280502419319742703714127965129108369502268027438960190148908627631183759468568) (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96929960111977846656580718901992126900689381122378578147440374614228903251999261106227906461932524646798870769076515114785856773384606338067435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58547167673 : Int) * (1622074068553794335816101366250474111765439343612317762675214170161140423047260147243786893023606384521090809802652255117234373921 : Int) * (96929960111977846656580718901992126900689381122378578147440374614228903251999261106227906461932524646798870769076515114785856773384606338067435302734375 : Int) = (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 491208646215 * 197329507244772728611447491196095347828077279688887974122364002888338090512776869253194862479060739524932571669791032558048224528613525390625 := rfl
  have hBridge32 : ((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) = N3.frac (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833) (96929960111977846656580718901992126900689381122378578147440374614228903251999261106227906461932524646798870769076515114785856773384606338067435302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491208646215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58547167673 : Int) * (-58547167673 : Int) * (241285934116373033826225 : Int) = (3427770842530376234929 : Int) * 491208646215 * 491208646215 := rfl
  have hBridge37 : (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) = N3.frac (3427770842530376234929) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082P02LogY ^ 2) = (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogY) := pow_two q11EdgeS004G015082P02LogY
  have hBridge39 : (q11EdgeS004G015082P02LogY ^ 2) = N3.frac (3427770842530376234929) (241285934116373033826225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241285934116373033826225 - (3427770842530376234929 : Int) * 1) * (241285934116373033826225 : Int) = (237858163273842657591296 : Int) * 1 * 241285934116373033826225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2)) = N3.frac (237858163273842657591296) (241285934116373033826225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (96929960111977846656580718901992126900689381122378578147440374614228903251999261106227906461932524646798870769076515114785856773384606338067435302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241285934116373033826225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95552947845364646693031750234632317218911222494313441832104169295058583216824650985534325877269945218272125353886753160036850228629367842406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (237858163273842657591296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 241285934116373033826225 * (95552947845364646693031750234632317218911222494313441832104169295058583216824650985534325877269945218272125353886753160036850228629367842406400000000000 : Int) = (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 96929960111977846656580718901992126900689381122378578147440374614228903251999261106227906461932524646798870769076515114785856773384606338067435302734375 * (237858163273842657591296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))) = N3.frac (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833) (95552947845364646693031750234632317218911222494313441832104169295058583216824650985534325877269945218272125353886753160036850228629367842406400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95552947845364646693031750234632317218911222494313441832104169295058583216824650985534325877269945218272125353886753160036850228629367842406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * (47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 : Int) = (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 1 * 95552947845364646693031750234632317218911222494313441832104169295058583216824650985534325877269945218272125353886753160036850228629367842406400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2)))) = N3.frac (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833) (47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G015082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865322957085 : Int) * 274877906944 - (216330739271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865322957084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216330739271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (865322957084 : Int) = (1 : Int) * 1099511627776 * (216330739271 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) / q11EdgeS004G015082P02LogDown) = N3.frac (1) (865322957084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-352806583741545964720656420517728759596527317209453280502419319742703714127965129108369502268027438960190148908627631183759468568 : Int) * 47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 - (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375) * (105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000 : Int) = (-25175377800113913990235981749501577930377076003633132228474130601992552314191944071387524018203818257504953812354350160235838813013018399156785494718071 : Int) * 1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 * 47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) = N3.frac (-25175377800113913990235981749501577930377076003633132228474130601992552314191944071387524018203818257504953812354350160235838813013018399156785494718071) (105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25175377800113913990235981749501577930377076003633132228474130601992552314191944071387524018203818257504953812354350160235838813013018399156785494718071 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000) * (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Int) = (5885526673092739205686280117314816120792038567432225634351265110747382198017788960083934109315693912557810982262623801569183266865990510401768584877974802348357 : Int) * 105108242629901111362334925258095548940802344743744786015314586224564441538507116084087758464996939740099337889275428476040535251492304626647040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogK : Rat) * L2.lo)) = N3.frac (5885526673092739205686280117314816120792038567432225634351265110747382198017788960083934109315693912557810982262623801569183266865990510401768584877974802348357) (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-352806583741545964720656420517728759596527317209453280502419319742703714127965129108369502268027438960190148908627631183759468568 : Int) * 47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 + (94967842469644293599382955983030891137276919296981429559501985061609841777046093443932660033332796941709615446375233620460293161991965455833 : Int) * 1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375) * (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) = (-125876888998480277416847734288321464620258700413145568917837061559653717899604303837842606035252572766791447529054139261358938925414965546220104233562029 : Int) * 1472982066051572568155120310251349705814373034147487371602490534533542256953956252940114646735604749941496499809462580022412109375 * 47776473922682323346515875117316158609455611247156720916052084647529291608412325492767162938634972609136062676943376580018425114314683921203200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) = N3.frac (-125876888998480277416847734288321464620258700413145568917837061559653717899604303837842606035252572766791447529054139261358938925414965546220104233562029) (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865322957084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-125876888998480277416847734288321464620258700413145568917837061559653717899604303837842606035252572766791447529054139261358938925414965546220104233562029 : Int) * 865322957084 + (1 : Int) * 525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000) * (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) = (-125876888997872942075924276749480155232661108042617701407909917607499571087639076067412084049570093126386326035315164664880848172211889422367304233562029 : Int) * 525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 * 865322957084 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) / q11EdgeS004G015082P02LogDown)) = N3.frac (-125876888997872942075924276749480155232661108042617701407909917607499571087639076067412084049570093126386326035315164664880848172211889422367304233562029) (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-125876888997872942075924276749480155232661108042617701407909917607499571087639076067412084049570093126386326035315164664880848172211889422367304233562029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000) * (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Int) = (5885526673119073462290837875364881995136253618488172072084358458890943119340775192034824543464464120780265285105461257952965876941634620344903629727029968815803 : Int) * 525541213149505556811674626290477744704011723718723930076572931122822207692535580420438792324984698700496689446377142380202676257461523133235200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) / q11EdgeS004G015082P02LogDown)) + ((q11EdgeS004G015082P02LogK : Rat) * L2.hi)) = N3.frac (5885526673119073462290837875364881995136253618488172072084358458890943119340775192034824543464464120780265285105461257952965876941634620344903629727029968815803) (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260893297643 : Int) * 5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 ≤ (5885526673092739205686280117314816120792038567432225634351265110747382198017788960083934109315693912557810982262623801569183266865990510401768584877974802348357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1040696602090550176870176837785424488519196434591333842482048857771343148944958958588318907986715126854702993984751352516694766979541009178093260353872469164032 rfl
  have hInt115 : (5885526673092739205686280117314816120792038567432225634351265110747382198017788960083934109315693912557810982262623801569183266865990510401768584877974802348357 : Int) * 1099511627776 < ((1260893297643 : Int)+1) * 5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4091541807572590026368833184582522237105918054849329537171983672724967473052458818955028673311963571392334988890025428539971993347231677669906739646127530835967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogK : Rat) * L2.lo))) = N3.frac (1260893297643) 1099511627776 := root129_rdn_cert (1260893297643 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260893297649 : Int)-1) * 5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 < (5885526673119073462290837875364881995136253618488172072084358458890943119340775192034824543464464120780265285105461257952965876941634620344903629727029968815803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4334325899323028454912223930182258175916239383570111585296422542148649376518111414413249592738511668122989050727087619626714780588797533513503558598075642544127 rfl
  have hInt119 : (5885526673119073462290837875364881995136253618488172072084358458890943119340775192034824543464464120780265285105461257952965876941634620344903629727029968815803 : Int) * 1099511627776 ≤ (1260893297649 : Int) * 5132238409663140203239010022367946725625114489440663379654032530496310621997417777543347581298678698247037982874776781056666760326772686848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797912510340111748326786092185688549708875105870551794357609988347661245479306363130097988560167030124048932147689161429951979737975153334496441401924357455872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) / q11EdgeS004G015082P02LogDown)) + ((q11EdgeS004G015082P02LogK : Rat) * L2.hi))) = N3.frac (1260893297649) 1099511627776 := root129_rup_cert (1260893297649 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082P02LogPositive.lo = N3.frac (1260893297643) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G015082P02LogPositive.hi = N3.frac (1260893297649) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260893297643 : Int) * 1099511627776 = (1260893297643 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogK : Rat) * L2.lo))) = q11EdgeS004G015082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260893297649 : Int) * 1099511627776 = (1260893297649 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082P02LogY * q11EdgeS004G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P02LogY) * q11EdgeS004G015082P02LogP6) / ((1 : Rat) - (q11EdgeS004G015082P02LogY ^ 2))))) + ((q11EdgeS004G015082P02LogUp - q11EdgeS004G015082P02LogDown) / q11EdgeS004G015082P02LogDown)) + ((q11EdgeS004G015082P02LogK : Rat) * L2.hi))) = q11EdgeS004G015082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082P02LogValue : QI := ⟨((1260893297643 : Rat) / 1099511627776), ((1260893297649 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P02LogValue_exact : logI q11EdgeS004G015082P02LogArgument = q11EdgeS004G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P02LogArgument q11EdgeS004G015082P02LogK q11EdgeS004G015082P02LogPositive q11EdgeS004G015082P02LogValue q11EdgeS004G015082P02LogK_exact q11EdgeS004G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02LogArgument = N3.frac (95086342089394810879469979203857235401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (95086342089394810879469979203857235401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95086342089394810879469979203857235400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P02LogPositive.lo = N3.frac (1260893297643) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082P02LogPositive.hi = N3.frac (1260893297649) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P02LogValue.lo = N3.frac (1260893297643) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082P02LogValue.hi = N3.frac (1260893297649) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1260893297643 : Int) * 1099511627776 = (1260893297643 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082P02LogPositive.lo = q11EdgeS004G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260893297649 : Int) * 1099511627776 = (1260893297649 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P02LogPositive.hi = q11EdgeS004G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P02AtanMagnitude : Rat := ((8909955592241683549 : Rat) / 3962200579687500000)
def q11EdgeS004G015082P02AtanReduced : Rat := ((3962200579687500000 : Rat) / 8909955592241683549)
def q11EdgeS004G015082P02AtanRatio : Rat := ((-985554432866683549 : Rat) / 21782111764170867098)
def q11EdgeS004G015082P02AtanDown : Rat := ((-24874276895 : Rat) / 549755813888)
def q11EdgeS004G015082P02AtanUp : Rat := ((-49748553789 : Rat) / 1099511627776)
def q11EdgeS004G015082P02AtanIndex : Nat := 2
theorem q11EdgeS004G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P02AtanArgument = q11EdgeS004G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P02AtanArgument = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (8909955592241683549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8909955592241683549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P02AtanMagnitude = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8909955592241683549 : Int) * 3962200579687500000 = (8909955592241683549 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082P02AtanArgument = q11EdgeS004G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P02AtanMagnitude = q11EdgeS004G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P02AtanMagnitude = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (1 : Int) * 3962200579687500000 < (8909955592241683549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4947755012554183548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3962200579687500000 * (8909955592241683549 : Int) = (3962200579687500000 : Int) * 1 * (8909955592241683549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P02AtanMagnitude) = N3.frac (3962200579687500000) (8909955592241683549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P02AtanReduced = N3.frac (3962200579687500000) (8909955592241683549) := rfl
  have hInt14 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3962200579687500000 : Int) * 8909955592241683549 = (3962200579687500000 : Int) * 8909955592241683549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P02AtanMagnitude) = q11EdgeS004G015082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P02AtanIndex_exact : atIdx q11EdgeS004G015082P02AtanReduced = q11EdgeS004G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P02AtanReduced = N3.frac (3962200579687500000) (8909955592241683549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8909955592241683549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8909955592241683548 rfl
  have hInt12 : (1 : Int) * 8909955592241683549 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22787649045258316451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8909955592241683549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8909955592241683548 rfl
  have hInt24 : (3 : Int) * 8909955592241683549 ≤ (3962200579687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4967737860774949353 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8909955592241683549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8909955592241683548 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3962200579687500000 : Int) * 8 < (5 : Int) * 8909955592241683549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852173323708417744 rfl
  have hBridge37 : q11EdgeS004G015082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P02AtanIndex]
theorem q11EdgeS004G015082P02AtanRatio_exact : (q11EdgeS004G015082P02AtanReduced - (q11EdgeS004G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P02AtanReduced * ((q11EdgeS004G015082P02AtanIndex : Rat) / 4)) = q11EdgeS004G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P02AtanReduced = N3.frac (3962200579687500000) (8909955592241683549) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17819911184483367098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3962200579687500000 : Int) * 2 - (1 : Int) * 8909955592241683549) * (17819911184483367098 : Int) = (-985554432866683549 : Int) * 8909955592241683549 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P02AtanReduced - ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-985554432866683549) (17819911184483367098) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962200579687500000 : Int) * (1 : Int) * (8909955592241683549 : Int) = (1981100289843750000 : Int) * 8909955592241683549 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P02AtanReduced * ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1981100289843750000) (8909955592241683549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8909955592241683549 + (1981100289843750000 : Int) * 1) * (8909955592241683549 : Int) = (10891055882085433549 : Int) * 1 * 8909955592241683549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P02AtanReduced * ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10891055882085433549) (8909955592241683549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17819911184483367098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8909955592241683549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21782111764170867098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10891055882085433549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-985554432866683549 : Int) * 8909955592241683549 * (21782111764170867098 : Int) = (-985554432866683549 : Int) * 17819911184483367098 * (10891055882085433549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P02AtanReduced - ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P02AtanReduced * ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-985554432866683549) (21782111764170867098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P02AtanRatio = N3.frac (-985554432866683549) (21782111764170867098) := rfl
  have hInt35 : (21782111764170867098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21782111764170867098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-985554432866683549 : Int) * 21782111764170867098 = (-985554432866683549 : Int) * 21782111764170867098 := rfl
  have hBridge38 : ((q11EdgeS004G015082P02AtanReduced - ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P02AtanReduced * ((q11EdgeS004G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P02AtanDown_exact : rdn q11EdgeS004G015082P02AtanRatio = q11EdgeS004G015082P02AtanDown := by
  have hBridge1 : q11EdgeS004G015082P02AtanRatio = N3.frac (-985554432866683549) (21782111764170867098) := rfl
  have hInt2 : 0 < (21782111764170867098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-49748553790 : Int) * 21782111764170867098 ≤ (-985554432866683549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16546433616123544396 rfl
  have hInt4 : (-985554432866683549 : Int) * 1099511627776 < ((-49748553790 : Int)+1) * 21782111764170867098 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5235678148047322701 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P02AtanRatio) = N3.frac (-49748553790) 1099511627776 := root129_rdn_cert (-49748553790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49748553790 : Int) * 549755813888 = (-24874276895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P02AtanRatio) = q11EdgeS004G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P02AtanUp_exact : rup q11EdgeS004G015082P02AtanRatio = q11EdgeS004G015082P02AtanUp := by
  have hBridge1 : q11EdgeS004G015082P02AtanRatio = N3.frac (-985554432866683549) (21782111764170867098) := rfl
  have hInt2 : 0 < (21782111764170867098 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-49748553789 : Int)-1) * 21782111764170867098 < (-985554432866683549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16546433616123544395 rfl
  have hInt4 : (-985554432866683549 : Int) * 1099511627776 ≤ (-49748553789 : Int) * 21782111764170867098 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5235678148047322702 rfl
  have hBridge5 : (rup q11EdgeS004G015082P02AtanRatio) = N3.frac (-49748553789) 1099511627776 := root129_rup_cert (-49748553789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P02AtanUp = N3.frac (-49748553789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49748553789 : Int) * 1099511627776 = (-49748553789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P02AtanRatio) = q11EdgeS004G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P02AtanH0 : Rat := ((1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G015082P02AtanH1 : Rat := ((1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G015082P02AtanH2 : Rat := ((19103709354837284630956308780295656513241069665617586367642404679723173637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G015082P02AtanH3 : Rat := ((9028666532724567264160199933402309545402207643839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G015082P02AtanH4 : Rat := ((3318977437080788052872759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P02AtanP1 : Rat := ((618729651049130841025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G015082P02AtanP2 : Rat := ((382826381087379217243883304089823823050625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G015082P02AtanP3 : Rat := ((236866033182595725659341193580521735954487828152432987401890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G015082P02AtanP4 : Rat := ((146556038056459300031812406988213259573072769742239805216313887717429991081312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G015082P02AtanP5 : Rat := ((90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G015082P02AtanP6 : Rat := ((56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G015082P02AtanH6_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 6 0 = q11EdgeS004G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P02AtanH5_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 5 1 = q11EdgeS004G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-618729651049130841025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH6)) = q11EdgeS004G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 5 0 q11EdgeS004G015082P02AtanH6 q11EdgeS004G015082P02AtanH5 q11EdgeS004G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05ee60e7d66dfec5 : q11EdgeS004G015082P02AtanH4 = N3.frac (3318977437080788052872759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanH4_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 4 2 = q11EdgeS004G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH4 = N3.frac (3318977437080788052872759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05ee60e7d66dfec5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-618729651049130841025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-618729651049130841025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH5) = N3.frac (-618729651049130841025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-618729651049130841025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318977437080788052872759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH5)) = N3.frac (3318977437080788052872759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318977437080788052872759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318977437080788052872759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH5)) = q11EdgeS004G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 4 1 q11EdgeS004G015082P02AtanH5 q11EdgeS004G015082P02AtanH4 q11EdgeS004G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ff96a5730be2ee3 : q11EdgeS004G015082P02AtanH3 = N3.frac (9028666532724567264160199933402309545402207643839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanH3_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 3 3 = q11EdgeS004G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH3 = N3.frac (9028666532724567264160199933402309545402207643839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ff96a5730be2ee3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH4 = N3.frac (3318977437080788052872759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_05ee60e7d66dfec5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-618729651049130841025 : Int) * (3318977437080788052872759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2053549751484934603585709861384519816982137975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH4) = N3.frac (-2053549751484934603585709861384519816982137975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2053549751484934603585709861384519816982137975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028666532724567264160199933402309545402207643839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH4)) = N3.frac (9028666532724567264160199933402309545402207643839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028666532724567264160199933402309545402207643839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028666532724567264160199933402309545402207643839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH4)) = q11EdgeS004G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 3 2 q11EdgeS004G015082P02AtanH4 q11EdgeS004G015082P02AtanH3 q11EdgeS004G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0364cf093715527c : q11EdgeS004G015082P02AtanH2 = N3.frac (19103709354837284630956308780295656513241069665617586367642404679723173637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanH2_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 2 4 = q11EdgeS004G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH2 = N3.frac (19103709354837284630956308780295656513241069665617586367642404679723173637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0364cf093715527c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH3 = N3.frac (9028666532724567264160199933402309545402207643839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ff96a5730be2ee3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618729651049130841025 : Int) * (9028666532724567264160199933402309545402207643839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5586303693231637562566893987251608190680881047745032653622493729694975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH3) = N3.frac (-5586303693231637562566893987251608190680881047745032653622493729694975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5586303693231637562566893987251608190680881047745032653622493729694975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19103709354837284630956308780295656513241069665617586367642404679723173637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH3)) = N3.frac (19103709354837284630956308780295656513241069665617586367642404679723173637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19103709354837284630956308780295656513241069665617586367642404679723173637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19103709354837284630956308780295656513241069665617586367642404679723173637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH3)) = q11EdgeS004G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 2 3 q11EdgeS004G015082P02AtanH3 q11EdgeS004G015082P02AtanH2 q11EdgeS004G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0909d2975e6a0370 : q11EdgeS004G015082P02AtanH1 = N3.frac (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanH1_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 1 5 = q11EdgeS004G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH1 = N3.frac (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0909d2975e6a0370
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH2 = N3.frac (19103709354837284630956308780295656513241069665617586367642404679723173637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0364cf093715527c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618729651049130841025 : Int) * (19103709354837284630956308780295656513241069665617586367642404679723173637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2364006284572497917759915334765351486331808293144861742791230056911746437880321194393583611585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH2) = N3.frac (-2364006284572497917759915334765351486331808293144861742791230056911746437880321194393583611585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2364006284572497917759915334765351486331808293144861742791230056911746437880321194393583611585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH2)) = N3.frac (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH2)) = q11EdgeS004G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 1 4 q11EdgeS004G015082P02AtanH2 q11EdgeS004G015082P02AtanH1 q11EdgeS004G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94f8f8580794f90f : q11EdgeS004G015082P02AtanH0 = N3.frac (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanH0_exact : hsum (-q11EdgeS004G015082P02AtanDown ^ 2) 0 6 = q11EdgeS004G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge8 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (-618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P02AtanH0 = N3.frac (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94f8f8580794f90f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P02AtanH1 = N3.frac (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0909d2975e6a0370
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618729651049130841025 : Int) * (1925030545659686209243372952341666439424702350552116036139109595751419334246994550115388612022591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1191073477774935582721740167762919950879942041454943255994774501578930515767210284520796832971872686849118322129595775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH1) = N3.frac (-1191073477774935582721740167762919950879942041454943255994774501578930515767210284520796832971872686849118322129595775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1191073477774935582721740167762919950879942041454943255994774501578930515767210284520796832971872686849118322129595775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH1)) = N3.frac (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P02AtanDown ^ 2)) * q11EdgeS004G015082P02AtanH1)) = q11EdgeS004G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P02AtanDown ^ 2) 0 5 q11EdgeS004G015082P02AtanH1 q11EdgeS004G015082P02AtanH0 q11EdgeS004G015082P02AtanH1_exact hBridge33
theorem q11EdgeS004G015082P02AtanP0_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47d7f3b2e0e71dd7 : q11EdgeS004G015082P02AtanP1 = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP1_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP1 = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47d7f3b2e0e71dd7
  have hBridge2 : q11EdgeS004G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP0 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618729651049130841025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (618729651049130841025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP0 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 0 q11EdgeS004G015082P02AtanP0 q11EdgeS004G015082P02AtanP1 q11EdgeS004G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cbbadde687aa8b88 : q11EdgeS004G015082P02AtanP2 = N3.frac (382826381087379217243883304089823823050625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP2_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP2 = N3.frac (382826381087379217243883304089823823050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbbadde687aa8b88
  have hBridge2 : q11EdgeS004G015082P02AtanP1 = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47d7f3b2e0e71dd7
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618729651049130841025 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (382826381087379217243883304089823823050625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP1 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (382826381087379217243883304089823823050625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382826381087379217243883304089823823050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (382826381087379217243883304089823823050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP1 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 1 q11EdgeS004G015082P02AtanP1 q11EdgeS004G015082P02AtanP2 q11EdgeS004G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c643bbc2f0d5718e : q11EdgeS004G015082P02AtanP3 = N3.frac (236866033182595725659341193580521735954487828152432987401890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP3_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP3 = N3.frac (236866033182595725659341193580521735954487828152432987401890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c643bbc2f0d5718e
  have hBridge2 : q11EdgeS004G015082P02AtanP2 = N3.frac (382826381087379217243883304089823823050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbbadde687aa8b88
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382826381087379217243883304089823823050625 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (236866033182595725659341193580521735954487828152432987401890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP2 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (236866033182595725659341193580521735954487828152432987401890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236866033182595725659341193580521735954487828152432987401890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (236866033182595725659341193580521735954487828152432987401890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP2 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 2 q11EdgeS004G015082P02AtanP2 q11EdgeS004G015082P02AtanP3 q11EdgeS004G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f982560781dc7b1c : q11EdgeS004G015082P02AtanP4 = N3.frac (146556038056459300031812406988213259573072769742239805216313887717429991081312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP4_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP4 = N3.frac (146556038056459300031812406988213259573072769742239805216313887717429991081312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f982560781dc7b1c
  have hBridge2 : q11EdgeS004G015082P02AtanP3 = N3.frac (236866033182595725659341193580521735954487828152432987401890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c643bbc2f0d5718e
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236866033182595725659341193580521735954487828152432987401890625 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (146556038056459300031812406988213259573072769742239805216313887717429991081312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP3 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (146556038056459300031812406988213259573072769742239805216313887717429991081312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146556038056459300031812406988213259573072769742239805216313887717429991081312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (146556038056459300031812406988213259573072769742239805216313887717429991081312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP3 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 3 q11EdgeS004G015082P02AtanP3 q11EdgeS004G015082P02AtanP4 q11EdgeS004G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94d32e9120bbba20 : q11EdgeS004G015082P02AtanP5 = N3.frac (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP5_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP5 = N3.frac (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94d32e9120bbba20
  have hBridge2 : q11EdgeS004G015082P02AtanP4 = N3.frac (146556038056459300031812406988213259573072769742239805216313887717429991081312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f982560781dc7b1c
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146556038056459300031812406988213259573072769742239805216313887717429991081312890625 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP4 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP4 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 4 q11EdgeS004G015082P02AtanP4 q11EdgeS004G015082P02AtanP5 q11EdgeS004G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f7137ad6ae87467 : q11EdgeS004G015082P02AtanP6 = N3.frac (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanP6_exact : (q11EdgeS004G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P02AtanP6 = N3.frac (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f7137ad6ae87467
  have hBridge2 : q11EdgeS004G015082P02AtanP5 = N3.frac (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94d32e9120bbba20
  have hBridge3 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24874276895 : Int) * (-24874276895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (618729651049130841025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P02AtanDown ^ 2) = (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanDown) := pow_two q11EdgeS004G015082P02AtanDown
  have hBridge10 : (q11EdgeS004G015082P02AtanDown ^ 2) = N3.frac (618729651049130841025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90678566285816202411393331317532904019580228525101092260760285351368328352618590451590573352580087890625 : Int) * (618729651049130841025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P02AtanP5 * (q11EdgeS004G015082P02AtanDown ^ 2)) = N3.frac (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P02AtanP5 * (q11EdgeS004G015082P02AtanDown ^ 2)) = q11EdgeS004G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P02AtanDown ^ 2) 5 q11EdgeS004G015082P02AtanP5 q11EdgeS004G015082P02AtanP6 q11EdgeS004G015082P02AtanP5_exact hBridge19
def q11EdgeS004G015082P02AtanSeries : QI := ⟨((-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535 : Rat) / (693 * 2 ^ 507)), ((-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS004G015082P02AtanShifted : QI := ⟨((57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853 : Rat) / (330448150634765625 * 2 ^ 507)), ((11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS004G015082P02AtanPositive : QI := ⟨((31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Rat) / (66089630126953125 * 2 ^ 507)), ((159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G015082P02AtanValue : QI := ⟨((316759383957 : Rat) / 274877906944), ((633518767915 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d0f4d6c671ca47ae : q11EdgeS004G015082P02AtanSeries.lo = N3.frac (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fd67d6f4b10fd8b : q11EdgeS004G015082P02AtanSeries.hi = N3.frac (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanSeries_exact : atser q11EdgeS004G015082P02AtanRatio = q11EdgeS004G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P02AtanRatio q11EdgeS004G015082P02AtanDown q11EdgeS004G015082P02AtanUp q11EdgeS004G015082P02AtanH0 q11EdgeS004G015082P02AtanP6 q11EdgeS004G015082P02AtanSeries
    q11EdgeS004G015082P02AtanDown_exact q11EdgeS004G015082P02AtanUp_exact q11EdgeS004G015082P02AtanH0_exact q11EdgeS004G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02AtanDown = N3.frac (-24874276895) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082P02AtanUp = N3.frac (-49748553789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P02AtanH0 = N3.frac (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94f8f8580794f90f
  have hBridge7 : q11EdgeS004G015082P02AtanP6 = N3.frac (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f7137ad6ae87467
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24874276895 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24874276894 rfl
  have hBridge11 : q11EdgeS004G015082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-24874276895 : Int) * (1746366705344713006440278246353806639532016654082228547360847934563527321493677074752924740103683905814206446303958307457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-43439608988953267746503399380649610489008835471392784985727353006322019562731408549117863696434944482777671570058608274220961306015 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) = N3.frac (-43439608988953267746503399380649610489008835471392784985727353006322019562731408549117863696434944482777671570058608274220961306015) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P02AtanDown) = N3.frac (24874276895) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24874276895) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24874276895 : Int) * (56105517675658539392710114862867891294758234864428623249118924336029809599300819012737071955268457147889945993609824462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1395584182001647310325536541566230881870576396099240360662218688718959508947137570523102459646886657156056481631646674282286058349609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) = N3.frac (1395584182001647310325536541566230881870576396099240360662218688718959508947137570523102459646886657156056481631646674282286058349609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1395584182001647310325536541566230881870576396099240360662218688718959508947137570523102459646886657156056481631646674282286058349609375 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (107352629384742100794272041658940837066967415084556950820170668362996885303625966963315573818991281319696652433203590329406619873046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat)) = N3.frac (107352629384742100794272041658940837066967415084556950820170668362996885303625966963315573818991281319696652433203590329406619873046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-43439608988953267746503399380649610489008835471392784985727353006322019562731408549117863696434944482777671570058608274220961306015 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (107352629384742100794272041658940837066967415084556950820170668362996885303625966963315573818991281319696652433203590329406619873046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) - (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat))) = N3.frac (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-43439608988953267746503399380649610489008835471392784985727353006322019562731408549117863696434944482777671570058608274220961306015 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (107352629384742100794272041658940837066967415084556950820170668362996885303625966963315573818991281319696652433203590329406619873046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-13128816225177335472006437306262027066102365920304157317774505098165392025414779038371113585556017093179252639345356981383010555708210951457017991190127785 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) + (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat))) = N3.frac (-13128816225177335472006437306262027066102365920304157317774505098165392025414779038371113585556017093179252639345356981383010555708210951457017991190127785) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49748553789 : Int) * 549755813888 - (-24874276895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G015082P02AtanUp - q11EdgeS004G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-13128816225177335472006437306262027066102365920304157317774505098165392025414779038371113585556017093179252639345356981383010555708210951457017991190127785 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) + (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P02AtanUp - q11EdgeS004G015082P02AtanDown)) = N3.frac (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P02AtanSeries.lo = N3.frac (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0f4d6c671ca47ae
  have hBridge53 : q11EdgeS004G015082P02AtanSeries.hi = N3.frac (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fd67d6f4b10fd8b
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) - (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat))) = q11EdgeS004G015082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P02AtanDown * q11EdgeS004G015082P02AtanH0) + (((-q11EdgeS004G015082P02AtanDown) * q11EdgeS004G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P02AtanUp - q11EdgeS004G015082P02AtanDown)) = q11EdgeS004G015082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8efb9b2f2b375e2a : q11EdgeS004G015082P02AtanShifted.lo = N3.frac (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09d28069dfca70d1 : q11EdgeS004G015082P02AtanShifted.hi = N3.frac (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanShifted_exact : atanS q11EdgeS004G015082P02AtanReduced = q11EdgeS004G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P02AtanReduced q11EdgeS004G015082P02AtanRatio q11EdgeS004G015082P02AtanIndex q11EdgeS004G015082P02AtanSeries q11EdgeS004G015082P02AtanShifted
    q11EdgeS004G015082P02AtanIndex_exact q11EdgeS004G015082P02AtanRatio_exact q11EdgeS004G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P02AtanSeries.lo = N3.frac (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0f4d6c671ca47ae
  have hBridge9 : q11EdgeS004G015082P02AtanSeries.hi = N3.frac (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fd67d6f4b10fd8b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-13128816225177335620797181633514578766963415659596157492591342405361325862171325389484796616381607304334637952467272890482570828128387148014593135233096535 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P02AtanSeries.lo) = N3.frac (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-13128816224913252006995575170477426616853505538238266386028066498611510705466001863688240346451601550036796592468677286159971640953993977928484448500032681 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P02AtanSeries.hi) = N3.frac (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P02AtanShifted.lo = N3.frac (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8efb9b2f2b375e2a
  have hBridge21 : q11EdgeS004G015082P02AtanShifted.hi = N3.frac (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09d28069dfca70d1
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P02AtanSeries.lo) = q11EdgeS004G015082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P02AtanSeries.hi) = q11EdgeS004G015082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a789fee27d0b332b : q11EdgeS004G015082P02AtanPositive.lo = N3.frac (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e460f8af0a8e4d8e : q11EdgeS004G015082P02AtanPositive.hi = N3.frac (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P02AtanPositive_exact : atanP q11EdgeS004G015082P02AtanMagnitude = q11EdgeS004G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P02AtanMagnitude q11EdgeS004G015082P02AtanReduced q11EdgeS004G015082P02AtanShifted q11EdgeS004G015082P02AtanPositive
    q11EdgeS004G015082P02AtanReduced_exact q11EdgeS004G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02AtanMagnitude = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (1 : Int) * 3962200579687500000 < (8909955592241683549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4947755012554183548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P02AtanShifted.lo = N3.frac (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8efb9b2f2b375e2a
  have hBridge24 : q11EdgeS004G015082P02AtanShifted.hi = N3.frac (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09d28069dfca70d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) - (11586877871287195200153118346415005373284212010287639614886818709621113998296773232693466179156365363860484992445398960085179081868759361009410355173473083402466290316711 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P02AtanShifted.hi) = N3.frac (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (57934389356310051120693966354648892986498402990707604172913602461716972896093713516776887989303762279386287767465588566314819321581324529015123573115390323215886342353853 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P02AtanShifted.lo) = N3.frac (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P02AtanPositive.lo = N3.frac (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a789fee27d0b332b
  have hBridge46 : q11EdgeS004G015082P02AtanPositive.hi = N3.frac (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e460f8af0a8e4d8e
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P02AtanShifted.hi) = q11EdgeS004G015082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P02AtanShifted.lo) = q11EdgeS004G015082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P02AtanValue_exact : atanI q11EdgeS004G015082P02AtanArgument = q11EdgeS004G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P02AtanArgument q11EdgeS004G015082P02AtanMagnitude q11EdgeS004G015082P02AtanPositive q11EdgeS004G015082P02AtanValue
    q11EdgeS004G015082P02AtanMagnitude_exact q11EdgeS004G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02AtanArgument = N3.frac (8909955592241683549) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (8909955592241683549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8909955592241683549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P02AtanPositive.lo = N3.frac (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a789fee27d0b332b
  have hBridge10 : q11EdgeS004G015082P02AtanPositive.hi = N3.frac (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e460f8af0a8e4d8e
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1267037535828 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24550581784489640414314402641153647240014670394332577373940924713422649712810810689140995679838819025546634323942819964211555082753256445222634308803617965689614375059456 rfl
  have hInt13 : (31910291935016322171340587760603846897091074975011200825857964806515862327921491589663441024306463947074530080417155679357108357020461070569435370447423371193922155694681 : Int) * 1099511627776 < ((1267037535828 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3140576556233337074932917426003655158497694570362782722640141181238247759216038267574167576775580155429494485876505343520226640712302360758282068386782034310385624940543 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P02AtanPositive.lo) = N3.frac (1267037535828) 1099511627776 := root129_rdn_cert (1267037535828 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1267037535830 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122752987845052481384496245583438074636571395543034868280714027524919151922136336121350542696648045721646717036763493936191990201531542581403469303143939736750676919713791 rfl
  have hInt17 : (159551459675207535737466843138963442802609214937465530590773124243085292737412137242374170464811055499206666678262544610421021093110260761572399598075730919915578797132867 : Int) * 1099511627776 ≤ (1267037535830 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15702803858562406061740354752348437355990429280441932202191301948385335437997908662225273586423950183233927012333132602466918415796251448501112582808060263249323080286208 rfl
  have hBridge18 : (rup q11EdgeS004G015082P02AtanPositive.hi) = N3.frac (1267037535830) 1099511627776 := root129_rup_cert (1267037535830 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P02AtanValue.lo = N3.frac (316759383957) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G015082P02AtanValue.hi = N3.frac (633518767915) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267037535828 : Int) * 274877906944 = (316759383957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P02AtanPositive.lo) = q11EdgeS004G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1267037535830 : Int) * 549755813888 = (633518767915 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P02AtanPositive.hi) = q11EdgeS004G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P02 : EV := ⟨⟨((38251546037 : Rat) / 274877906944), ((153006184155 : Rat) / 1099511627776)⟩, ⟨((1260893297643 : Rat) / 2199023255552), ((1260893297649 : Rat) / 2199023255552)⟩, ⟨((316759383957 : Rat) / 274877906944), ((633518767915 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G015082P02AtU_exact : edge q11EdgeS004G015082P02U q11EdgeS004G015082Y = q11EdgeS004G015082P02 := by
  refine q11Edge082_exact q11EdgeS004G015082P02U q11EdgeS004G015082Y q11EdgeS004G015082P02LogArgument q11EdgeS004G015082P02AtanArgument q11EdgeS004G015082P02LogValue q11EdgeS004G015082P02AtanValue q11EdgeS004G015082P02
    q11EdgeS004G015082P02LogArgument_exact q11EdgeS004G015082P02AtanArgument_exact q11EdgeS004G015082P02LogValue_exact q11EdgeS004G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P02U = N3.frac (8909955592241683549) (5495913327066005000) := rfl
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
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (8909955592241683549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8909955592241683549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P02LogValue.lo = N3.frac (1260893297643) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082P02LogValue.hi = N3.frac (1260893297649) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1260893297643 : Int) * (2199023255552 : Int) = (1260893297643 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) = N3.frac (1260893297643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1260893297649 : Int) * (2199023255552 : Int) = (1260893297649 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) = N3.frac (1260893297649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P02AtanValue.lo = N3.frac (316759383957) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G015082P02AtanValue.hi = N3.frac (633518767915) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1260893297643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938129957909 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-938129957909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8909955592241683549 : Int) * (-938129957909 : Int) * (12085641216716310071486709760000 : Int) = (-8358696264720749754778667739041 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-8358696264720749754778667739041) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (316759383957 : Int) * (75535257604476937946791936 : Int) = (62753210736794039378671875 : Int) * 1099182665413201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.lo) = N3.frac (62753210736794039378671875) (75535257604476937946791936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (75535257604476937946791936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (294771736993080733450895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8358696264720749754778667739041 : Int) * 75535257604476937946791936 + (62753210736794039378671875 : Int) * 12085641216716310071486709760000) * (294771736993080733450895360000 : Int) = (41019937882104793800215420999 : Int) * 12085641216716310071486709760000 * 75535257604476937946791936 := rfl
  have hBridge57 : ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.lo)) = N3.frac (41019937882104793800215420999) (294771736993080733450895360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1260893297649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938129957903 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-938129957903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8909955592241683549 : Int) * (-938129957903 : Int) * (12085641216716310071486709760000 : Int) = (-8358696264667290021225217637747 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-8358696264667290021225217637747) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (633518767915 : Int) * (151070515208953875893583872 : Int) = (125506421473786188786328125 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.hi) = N3.frac (125506421473786188786328125) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8358696264667290021225217637747 : Int) * 151070515208953875893583872 + (125506421473786188786328125 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (1681817453235605081681032362253 : Int) * 12085641216716310071486709760000 * 151070515208953875893583872 := rfl
  have hBridge77 : ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.hi)) = N3.frac (1681817453235605081681032362253) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (294771736993080733450895360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (153006184148 : Int) * 294771736993080733450895360000 ≤ (41019937882104793800215420999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34313308069091514428868788224 rfl
  have hInt80 : (41019937882104793800215420999 : Int) * 1099511627776 < ((153006184148 : Int)+1) * 294771736993080733450895360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260458428923989219022026571775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.lo))) = N3.frac (153006184148) 1099511627776 := root129_rdn_cert (153006184148 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((153006184155 : Int)-1) * 12085641216716310071486709760000 < (1681817453235605081681032362253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5098539426148912942821385699327 rfl
  have hInt84 : (1681817453235605081681032362253 : Int) * 1099511627776 ≤ (153006184155 : Int) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6987101790567397128665324060672 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.hi))) = N3.frac (153006184155) 1099511627776 := root129_rup_cert (153006184155 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P02.g.lo = N3.frac (38251546037) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (153006184148 : Int) * 274877906944 = (38251546037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.lo))) = q11EdgeS004G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P02.g.hi = N3.frac (153006184155) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (153006184155 : Int) * 1099511627776 = (153006184155 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P02AtanValue.hi))) = q11EdgeS004G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P02.l.lo = N3.frac (1260893297643) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1260893297643 : Int) * 2199023255552 = (1260893297643 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.lo) = q11EdgeS004G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P02.l.hi = N3.frac (1260893297649) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1260893297649 : Int) * 2199023255552 = (1260893297649 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P02LogValue.hi) = q11EdgeS004G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P02.a.lo = N3.frac (316759383957) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (316759383957 : Int) * 274877906944 = (316759383957 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G015082P02AtanValue.lo = q11EdgeS004G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P02.a.hi = N3.frac (633518767915) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (633518767915 : Int) * 549755813888 = (633518767915 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G015082P02AtanValue.hi = q11EdgeS004G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P02_exact : edge (q11EdgeS004G015082X - pinnedEdge 2) q11EdgeS004G015082Y = q11EdgeS004G015082P02 := by
  rw [q11EdgeS004G015082P02U_exact]
  exact q11EdgeS004G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
