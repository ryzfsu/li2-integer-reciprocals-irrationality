/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G022.Coordinates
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
def q11EdgeS000G022082P07U : Rat := ((800637595236975530827 : Rat) / 625186170610903755625)
def q11EdgeS000G022082P07LogArgument : Rat := ((641630744719747303752176746840738427303929 : Rat) / 390857747923126058808822811136729719140625)
def q11EdgeS000G022082P07AtanArgument : Rat := ((800637595236975530827 : Rat) / 24701939456250000000)
theorem q11EdgeS000G022082P07U_exact : q11EdgeS000G022082X - pinnedEdge 7 = q11EdgeS000G022082P07U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (36 : Int) * 5001489364887230045000) * (625186170610903755625 : Int) = (800637595236975530827 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 7) = N3.frac (800637595236975530827) (625186170610903755625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P07U = N3.frac (800637595236975530827) (625186170610903755625) := rfl
  have hInt9 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800637595236975530827 : Int) * 625186170610903755625 = (800637595236975530827 : Int) * 625186170610903755625 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 7) = q11EdgeS000G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P07LogArgument_exact : q11EdgeS000G022082P07U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P07LogArgument := by
  have hBridge1 : q11EdgeS000G022082P07U = N3.frac (800637595236975530827) (625186170610903755625) := rfl
  have hInt2 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800637595236975530827 : Int) * (800637595236975530827 : Int) * (390857747923126058808822811136729719140625 : Int) = (641020558906847063206512684340738427303929 : Int) * 625186170610903755625 * 625186170610903755625 := rfl
  have hBridge6 : (q11EdgeS000G022082P07U * q11EdgeS000G022082P07U) = N3.frac (641020558906847063206512684340738427303929) (390857747923126058808822811136729719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07U ^ 2) = (q11EdgeS000G022082P07U * q11EdgeS000G022082P07U) := pow_two q11EdgeS000G022082P07U
  have hBridge8 : (q11EdgeS000G022082P07U ^ 2) = N3.frac (641020558906847063206512684340738427303929) (390857747923126058808822811136729719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641020558906847063206512684340738427303929 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 390857747923126058808822811136729719140625) * (390857747923126058808822811136729719140625 : Int) = (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P07U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P07LogArgument = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := rfl
  have hInt23 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 = (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 := rfl
  have hBridge26 : ((q11EdgeS000G022082P07U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P07AtanArgument_exact : q11EdgeS000G022082P07U / q11EdgeS000G022082Y = q11EdgeS000G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P07U = N3.frac (800637595236975530827) (625186170610903755625) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800637595236975530827 : Int) * 1000297872977446009 * (24701939456250000000 : Int) = (800637595236975530827 : Int) * 625186170610903755625 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P07U / q11EdgeS000G022082Y) = N3.frac (800637595236975530827) (24701939456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P07AtanArgument = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hInt10 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800637595236975530827 : Int) * 24701939456250000000 = (800637595236975530827 : Int) * 24701939456250000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P07U / q11EdgeS000G022082Y) = q11EdgeS000G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P07LogK : Int := 1
def q11EdgeS000G022082P07LogDown : Rat := ((902477267377 : Rat) / 1099511627776)
def q11EdgeS000G022082P07LogUp : Rat := ((451238633689 : Rat) / 549755813888)
def q11EdgeS000G022082P07LogY : Rat := ((-197034360399 : Rat) / 2001988895153)
theorem q11EdgeS000G022082P07LogK_exact : logRed q11EdgeS000G022082P07LogArgument = q11EdgeS000G022082P07LogK := by
  have hBridge1 : q11EdgeS000G022082P07LogArgument = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := rfl
  have hInt2 : (390857747923126058808822811136729719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-104656215257137697213580901849264603515831 : Int) * 641630744719747303752176746840738427303929 + (171803285701258853917560072303451072910848 : Int) * 390857747923126058808822811136729719140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P07LogArgument.num = (641630744719747303752176746840738427303929 : Int) ∧ q11EdgeS000G022082P07LogArgument.den = (390857747923126058808822811136729719140625 : Nat) := N3.canonical hInt2 (-104656215257137697213580901849264603515831) (171803285701258853917560072303451072910848) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641630744719747303752176746840738427303929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641630744719747303752176746840738427303929 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641630744719747303752176746840738427303929 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390857747923126058808822811136729719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390857747923126058808822811136729719140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390857747923126058808822811136729719140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641630744719747303752176746840738427303929 : Int) * 1 * (390857747923126058808822811136729719140625 : Int) = (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P07LogArgument / pow2z (0 : Int)) = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (390857747923126058808822811136729719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390857747923126058808822811136729719140624 rfl
  have hInt41 : (4 : Int) * 390857747923126058808822811136729719140625 < (641630744719747303752176746840738427303929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361461242466737676021238995975296405349286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641630744719747303752176746840738427303929 : Int) - (Nat.log2 390857747923126058808822811136729719140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G022082P07LogDown_exact : rdn (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK) = q11EdgeS000G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogArgument = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := rfl
  have hInt10 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781715495846252117617645622273459438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641630744719747303752176746840738427303929 : Int) * 1 * (781715495846252117617645622273459438281250 : Int) = (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK) = N3.frac (641630744719747303752176746840738427303929) (781715495846252117617645622273459438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781715495846252117617645622273459438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902477267377 : Int) * 781715495846252117617645622273459438281250 ≤ (641630744719747303752176746840738427303929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354269645370546916398173542265332294550654 rfl
  have hInt18 : (641630744719747303752176746840738427303929 : Int) * 1099511627776 < ((902477267377 : Int)+1) * 781715495846252117617645622273459438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427445850475705201219472080008127143730595 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK)) = N3.frac (902477267377) 1099511627776 := root129_rdn_cert (902477267377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P07LogDown = N3.frac (902477267377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902477267377 : Int) * 1099511627776 = (902477267377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK)) = q11EdgeS000G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P07LogUp_exact : rup (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK) = q11EdgeS000G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogArgument = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := rfl
  have hInt10 : (390857747923126058808822811136729719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781715495846252117617645622273459438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641630744719747303752176746840738427303929 : Int) * 1 * (781715495846252117617645622273459438281250 : Int) = (641630744719747303752176746840738427303929 : Int) * 390857747923126058808822811136729719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK) = N3.frac (641630744719747303752176746840738427303929) (781715495846252117617645622273459438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781715495846252117617645622273459438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902477267378 : Int)-1) * 781715495846252117617645622273459438281250 < (641630744719747303752176746840738427303929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354269645370546916398173542265332294550653 rfl
  have hInt18 : (641630744719747303752176746840738427303929 : Int) * 1099511627776 ≤ (902477267378 : Int) * 781715495846252117617645622273459438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427445850475705201219472080008127143730596 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK)) = N3.frac (902477267378) 1099511627776 := root129_rup_cert (902477267378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P07LogUp = N3.frac (451238633689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902477267378 : Int) * 549755813888 = (451238633689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P07LogArgument / pow2z q11EdgeS000G022082P07LogK)) = q11EdgeS000G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P07LogY_exact : logCoordinate q11EdgeS000G022082P07LogDown = q11EdgeS000G022082P07LogY := by
  have hBridge1 : q11EdgeS000G022082P07LogDown = N3.frac (902477267377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902477267377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197034360399 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P07LogDown - (1 : Rat)) = N3.frac (-197034360399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902477267377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001988895153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P07LogDown + (1 : Rat)) = N3.frac (2001988895153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197034360399 : Int) * 1099511627776 * (2001988895153 : Int) = (-197034360399 : Int) * 1099511627776 * (2001988895153 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P07LogDown - (1 : Rat)) / (q11EdgeS000G022082P07LogDown + (1 : Rat))) = N3.frac (-197034360399) (2001988895153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P07LogDown = ((q11EdgeS000G022082P07LogDown - (1 : Rat)) / (q11EdgeS000G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P07LogDown = N3.frac (-197034360399) (2001988895153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt23 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197034360399 : Int) * 2001988895153 = (-197034360399 : Int) * 2001988895153 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P07LogDown = q11EdgeS000G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P07LogH0 : Rat := ((399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468 : Rat) / 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865)
def q11EdgeS000G022082P07LogH1 : Rat := ((99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009 : Rat) / 298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955)
def q11EdgeS000G022082P07LogH2 : Rat := ((4992037416259322243776839046217675782445918125979220481323044942709643661408 : Rat) / 24787385121751251677447258555628956821035454359917000339805569023924258517665)
def q11EdgeS000G022082P07LogH3 : Rat := ((178042923729194798714584211792325672018482661651575 : Rat) / 1236907952645426724564789028937600159683655068378637)
def q11EdgeS000G022082P07LogH4 : Rat := ((44436957752075813070780308 : Rat) / 396787994095277033062447491)
def q11EdgeS000G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P07LogP1 : Rat := ((38822539177843019439201 : Rat) / 4007959536315929626893409)
def q11EdgeS000G022082P07LogP2 : Rat := ((1507189548215156147740417465930024768535518401 : Rat) / 16063739644745801617724532843345456619268247641281)
def q11EdgeS000G022082P07LogP3 : Rat := ((58512925284018420058530706583560223552500475043105748529460836237601 : Rat) / 64382818498055199162200671573062225509182998337446754129365114347855216929)
def q11EdgeS000G022082P07LogP4 : Rat := ((2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801 : Rat) / 258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961)
def q11EdgeS000G022082P07LogP5 : Rat := ((88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001 : Rat) / 1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049)
def q11EdgeS000G022082P07LogP6 : Rat := ((3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201 : Rat) / 4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041)
theorem q11EdgeS000G022082P07LogH6_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 6 0 = q11EdgeS000G022082P07LogH6 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P07LogH5_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 5 1 = q11EdgeS000G022082P07LogH5 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4007959536315929626893409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH6)) = q11EdgeS000G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 5 0 q11EdgeS000G022082P07LogH6 q11EdgeS000G022082P07LogH5 q11EdgeS000G022082P07LogH6_exact hBridge32
theorem q11EdgeS000G022082P07LogH4_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 4 2 = q11EdgeS000G022082P07LogH4 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH4 = N3.frac (44436957752075813070780308) (396787994095277033062447491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44087554899475225895827499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (1 : Int) * (44087554899475225895827499 : Int) = (38822539177843019439201 : Int) * 4007959536315929626893409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH5) = N3.frac (38822539177843019439201) (44087554899475225895827499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44087554899475225895827499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396787994095277033062447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44087554899475225895827499 + (38822539177843019439201 : Int) * 9) * (396787994095277033062447491 : Int) = (44436957752075813070780308 : Int) * 9 * 44087554899475225895827499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH5)) = N3.frac (44436957752075813070780308) (396787994095277033062447491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396787994095277033062447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396787994095277033062447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44436957752075813070780308 : Int) * 396787994095277033062447491 = (44436957752075813070780308 : Int) * 396787994095277033062447491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH5)) = q11EdgeS000G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 4 1 q11EdgeS000G022082P07LogH5 q11EdgeS000G022082P07LogH4 q11EdgeS000G022082P07LogH5_exact hBridge32
theorem q11EdgeS000G022082P07LogH3_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 3 3 = q11EdgeS000G022082P07LogH3 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH3 = N3.frac (178042923729194798714584211792325672018482661651575) (1236907952645426724564789028937600159683655068378637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH4 = N3.frac (44436957752075813070780308) (396787994095277033062447491) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396787994095277033062447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176701136092203817794969861276800022811950724054091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (44436957752075813070780308 : Int) * (176701136092203817794969861276800022811950724054091 : Int) = (191683948141568702802050073646521315218848228212 : Int) * 4007959536315929626893409 * 396787994095277033062447491 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH4) = N3.frac (191683948141568702802050073646521315218848228212) (176701136092203817794969861276800022811950724054091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176701136092203817794969861276800022811950724054091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1236907952645426724564789028937600159683655068378637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176701136092203817794969861276800022811950724054091 + (191683948141568702802050073646521315218848228212 : Int) * 7) * (1236907952645426724564789028937600159683655068378637 : Int) = (178042923729194798714584211792325672018482661651575 : Int) * 7 * 176701136092203817794969861276800022811950724054091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH4)) = N3.frac (178042923729194798714584211792325672018482661651575) (1236907952645426724564789028937600159683655068378637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1236907952645426724564789028937600159683655068378637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236907952645426724564789028937600159683655068378637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178042923729194798714584211792325672018482661651575 : Int) * 1236907952645426724564789028937600159683655068378637 = (178042923729194798714584211792325672018482661651575 : Int) * 1236907952645426724564789028937600159683655068378637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH4)) = q11EdgeS000G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 3 2 q11EdgeS000G022082P07LogH4 q11EdgeS000G022082P07LogH3 q11EdgeS000G022082P07LogH4_exact hBridge32
theorem q11EdgeS000G022082P07LogH2_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 2 4 = q11EdgeS000G022082P07LogH2 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH2 = N3.frac (4992037416259322243776839046217675782445918125979220481323044942709643661408) (24787385121751251677447258555628956821035454359917000339805569023924258517665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH3 = N3.frac (178042923729194798714584211792325672018482661651575) (1236907952645426724564789028937600159683655068378637) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1236907952645426724564789028937600159683655068378637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4957477024350250335489451711125791364207090871983400067961113804784851703533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (178042923729194798714584211792325672018482661651575 : Int) * (4957477024350250335489451711125791364207090871983400067961113804784851703533 : Int) = (6912078381814381657477467018376883647765450799164082672386227584958391575 : Int) * 4007959536315929626893409 * 1236907952645426724564789028937600159683655068378637 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH3) = N3.frac (6912078381814381657477467018376883647765450799164082672386227584958391575) (4957477024350250335489451711125791364207090871983400067961113804784851703533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4957477024350250335489451711125791364207090871983400067961113804784851703533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24787385121751251677447258555628956821035454359917000339805569023924258517665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4957477024350250335489451711125791364207090871983400067961113804784851703533 + (6912078381814381657477467018376883647765450799164082672386227584958391575 : Int) * 5) * (24787385121751251677447258555628956821035454359917000339805569023924258517665 : Int) = (4992037416259322243776839046217675782445918125979220481323044942709643661408 : Int) * 5 * 4957477024350250335489451711125791364207090871983400067961113804784851703533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH3)) = N3.frac (4992037416259322243776839046217675782445918125979220481323044942709643661408) (24787385121751251677447258555628956821035454359917000339805569023924258517665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24787385121751251677447258555628956821035454359917000339805569023924258517665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24787385121751251677447258555628956821035454359917000339805569023924258517665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4992037416259322243776839046217675782445918125979220481323044942709643661408 : Int) * 24787385121751251677447258555628956821035454359917000339805569023924258517665 = (4992037416259322243776839046217675782445918125979220481323044942709643661408 : Int) * 24787385121751251677447258555628956821035454359917000339805569023924258517665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH3)) = q11EdgeS000G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 2 3 q11EdgeS000G022082P07LogH3 q11EdgeS000G022082P07LogH2 q11EdgeS000G022082P07LogH3_exact hBridge32
theorem q11EdgeS000G022082P07LogH1_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 1 5 = q11EdgeS000G022082P07LogH1 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH1 = N3.frac (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009) (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH2 = N3.frac (4992037416259322243776839046217675782445918125979220481323044942709643661408) (24787385121751251677447258555628956821035454359917000339805569023924258517665) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24787385121751251677447258555628956821035454359917000339805569023924258517665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (4992037416259322243776839046217675782445918125979220481323044942709643661408 : Int) * (99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985 : Int) = (193803568169985779183619221154146127598825650087853905402759272400420948222842605954030716486055008 : Int) * 4007959536315929626893409 * 24787385121751251677447258555628956821035454359917000339805569023924258517665 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH2) = N3.frac (193803568169985779183619221154146127598825650087853905402759272400420948222842605954030716486055008) (99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985 + (193803568169985779183619221154146127598825650087853905402759272400420948222842605954030716486055008 : Int) * 3) * (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 : Int) = (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009 : Int) * 3 * 99346836579058519513738846426817113008702929038087908393632082307979177758635590865348365721298569985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH2)) = N3.frac (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009) (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009 : Int) * 298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 = (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009 : Int) * 298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH2)) = q11EdgeS000G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 1 4 q11EdgeS000G022082P07LogH2 q11EdgeS000G022082P07LogH1 q11EdgeS000G022082P07LogH2_exact hBridge32
theorem q11EdgeS000G022082P07LogH0_exact : hsum (q11EdgeS000G022082P07LogY ^ 2) 0 6 = q11EdgeS000G022082P07LogH0 := by
  have hBridge1 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt2 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge6 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge8 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P07LogH0 = N3.frac (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468) (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P07LogH1 = N3.frac (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009) (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955) := rfl
  have hInt19 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38822539177843019439201 : Int) * (99928247283568476851289704090279551391499405988351470109840360125180440603304118683210457870756735009 : Int) * (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) = (1293156098379840825302248296332957008464747752348127680806548850548695937926753720140242393687844991430657908959260314562603 : Int) * 4007959536315929626893409 * 298040509737175558541216539280451339026108787114263725180896246923937533275906772596045097163895709955 := rfl
  have hBridge23 : ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH1) = N3.frac (1293156098379840825302248296332957008464747752348127680806548850548695937926753720140242393687844991430657908959260314562603) (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 + (1293156098379840825302248296332957008464747752348127680806548850548695937926753720140242393687844991430657908959260314562603 : Int) * 1) * (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) = (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468 : Int) * 1 * 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH1)) = N3.frac (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468) (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468 : Int) * 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 = (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468 : Int) * 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P07LogY ^ 2) * q11EdgeS000G022082P07LogH1)) = q11EdgeS000G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 0 5 q11EdgeS000G022082P07LogH1 q11EdgeS000G022082P07LogH0 q11EdgeS000G022082P07LogH1_exact hBridge32
theorem q11EdgeS000G022082P07LogP0_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P07LogP0 := by
  have hBridge1 : q11EdgeS000G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P07LogP1_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P07LogP1 := by
  have hBridge1 : q11EdgeS000G022082P07LogP1 = N3.frac (38822539177843019439201) (4007959536315929626893409) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38822539177843019439201 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 1 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP0 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38822539177843019439201 : Int) * 4007959536315929626893409 = (38822539177843019439201 : Int) * 4007959536315929626893409 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP0 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 0 q11EdgeS000G022082P07LogP0 q11EdgeS000G022082P07LogP1 q11EdgeS000G022082P07LogP0_exact hBridge19
theorem q11EdgeS000G022082P07LogP2_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P07LogP2 := by
  have hBridge1 : q11EdgeS000G022082P07LogP2 = N3.frac (1507189548215156147740417465930024768535518401) (16063739644745801617724532843345456619268247641281) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP1 = N3.frac (38822539177843019439201) (4007959536315929626893409) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16063739644745801617724532843345456619268247641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38822539177843019439201 : Int) * (38822539177843019439201 : Int) * (16063739644745801617724532843345456619268247641281 : Int) = (1507189548215156147740417465930024768535518401 : Int) * 4007959536315929626893409 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP1 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (1507189548215156147740417465930024768535518401) (16063739644745801617724532843345456619268247641281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16063739644745801617724532843345456619268247641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16063739644745801617724532843345456619268247641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1507189548215156147740417465930024768535518401 : Int) * 16063739644745801617724532843345456619268247641281 = (1507189548215156147740417465930024768535518401 : Int) * 16063739644745801617724532843345456619268247641281 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP1 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 1 q11EdgeS000G022082P07LogP1 q11EdgeS000G022082P07LogP2 q11EdgeS000G022082P07LogP1_exact hBridge19
theorem q11EdgeS000G022082P07LogP3_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P07LogP3 := by
  have hBridge1 : q11EdgeS000G022082P07LogP3 = N3.frac (58512925284018420058530706583560223552500475043105748529460836237601) (64382818498055199162200671573062225509182998337446754129365114347855216929) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP2 = N3.frac (1507189548215156147740417465930024768535518401) (16063739644745801617724532843345456619268247641281) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (16063739644745801617724532843345456619268247641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64382818498055199162200671573062225509182998337446754129365114347855216929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1507189548215156147740417465930024768535518401 : Int) * (38822539177843019439201 : Int) * (64382818498055199162200671573062225509182998337446754129365114347855216929 : Int) = (58512925284018420058530706583560223552500475043105748529460836237601 : Int) * 16063739644745801617724532843345456619268247641281 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP2 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (58512925284018420058530706583560223552500475043105748529460836237601) (64382818498055199162200671573062225509182998337446754129365114347855216929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64382818498055199162200671573062225509182998337446754129365114347855216929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64382818498055199162200671573062225509182998337446754129365114347855216929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58512925284018420058530706583560223552500475043105748529460836237601 : Int) * 64382818498055199162200671573062225509182998337446754129365114347855216929 = (58512925284018420058530706583560223552500475043105748529460836237601 : Int) * 64382818498055199162200671573062225509182998337446754129365114347855216929 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP2 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 2 q11EdgeS000G022082P07LogP2 q11EdgeS000G022082P07LogP3 q11EdgeS000G022082P07LogP2_exact hBridge19
theorem q11EdgeS000G022082P07LogP4_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P07LogP4 := by
  have hBridge1 : q11EdgeS000G022082P07LogP4 = N3.frac (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801) (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP3 = N3.frac (58512925284018420058530706583560223552500475043105748529460836237601) (64382818498055199162200671573062225509182998337446754129365114347855216929) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (64382818498055199162200671573062225509182998337446754129365114347855216929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58512925284018420058530706583560223552500475043105748529460836237601 : Int) * (38822539177843019439201 : Int) * (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 : Int) = (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801 : Int) * 64382818498055199162200671573062225509182998337446754129365114347855216929 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP3 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801) (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801 : Int) * 258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 = (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801 : Int) * 258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP3 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 3 q11EdgeS000G022082P07LogP3 q11EdgeS000G022082P07LogP4 q11EdgeS000G022082P07LogP3_exact hBridge19
theorem q11EdgeS000G022082P07LogP5_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P07LogP5 := by
  have hBridge1 : q11EdgeS000G022082P07LogP5 = N3.frac (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001) (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP4 = N3.frac (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801) (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2271620334249006498170894211523255208865939026977322828491028557948091507586291893809596801 : Int) * (38822539177843019439201 : Int) * (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 : Int) = (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001 : Int) * 258043731374177972762958042667057436386241374124903658165278135864880981191261274974930820055320961 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP4 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001) (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001 : Int) * 1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 = (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001 : Int) * 1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP4 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 4 q11EdgeS000G022082P07LogP4 q11EdgeS000G022082P07LogP5 q11EdgeS000G022082P07LogP4_exact hBridge19
theorem q11EdgeS000G022082P07LogP6_exact : (q11EdgeS000G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P07LogP6 := by
  have hBridge1 : q11EdgeS000G022082P07LogP6 = N3.frac (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201) (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041) := rfl
  have hBridge2 : q11EdgeS000G022082P07LogP5 = N3.frac (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001) (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049) := rfl
  have hBridge3 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hInt4 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge8 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge10 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge9.trans hBridge8
  have hInt11 : (1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88190069423566909748823304999563532263226267293868541441382090284984439285630885589574222014830831315650943596001 : Int) * (38822539177843019439201 : Int) * (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 : Int) = (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201 : Int) * 1034228833947682649871673059671040214765626574960808417882213178557697556058104275910467802777240290950662915533494830446049 * 4007959536315929626893409 := rfl
  have hBridge15 : (q11EdgeS000G022082P07LogP5 * (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201) (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201 : Int) * 4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 = (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201 : Int) * 4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 := rfl
  have hBridge19 : (q11EdgeS000G022082P07LogP5 * (q11EdgeS000G022082P07LogY ^ 2)) = q11EdgeS000G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07LogY ^ 2) 5 q11EdgeS000G022082P07LogP5 q11EdgeS000G022082P07LogP6 q11EdgeS000G022082P07LogP5_exact hBridge19
def q11EdgeS000G022082P07LogPositive : QI := ⟨((544994155029 : Rat) / 1099511627776), ((544994155031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P07LogPositive_exact : logPos q11EdgeS000G022082P07LogArgument q11EdgeS000G022082P07LogK = q11EdgeS000G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P07LogArgument q11EdgeS000G022082P07LogK q11EdgeS000G022082P07LogDown q11EdgeS000G022082P07LogUp q11EdgeS000G022082P07LogY q11EdgeS000G022082P07LogH0 q11EdgeS000G022082P07LogP6 q11EdgeS000G022082P07LogPositive
    q11EdgeS000G022082P07LogDown_exact q11EdgeS000G022082P07LogUp_exact q11EdgeS000G022082P07LogY_exact q11EdgeS000G022082P07LogH0_exact q11EdgeS000G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07LogDown = N3.frac (902477267377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P07LogUp = N3.frac (451238633689) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082P07LogY = N3.frac (-197034360399) (2001988895153) := rfl
  have hBridge7 : q11EdgeS000G022082P07LogH0 = N3.frac (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468) (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865) := rfl
  have hBridge8 : q11EdgeS000G022082P07LogP6 = N3.frac (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201) (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902477267377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902477267376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001988895153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001988895152 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197034360399 : Int) * 1 < (0 : Int) * 2001988895153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197034360398 rfl
  have hBridge16 : q11EdgeS000G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P07LogY) = N3.frac (197034360399) (2001988895153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197034360399) (2001988895153))
  have hInt18 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197034360399 : Int) * (399471257168237661025896376269683439693230979112259368565458622595262255020296899945670346462925357007435880389354770036291468 : Int) * (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) = (-78709563653928151478261262673948918074158054739156553505090745867157027865590626443877654564623229684438861379519984202400419415320775732 : Int) * 2001988895153 * 398178101069857820200594127973350482684766231359911240884652073744713559082370146225530104069237512016005222480395509721728865 := rfl
  have hBridge22 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0) = N3.frac (-78709563653928151478261262673948918074158054739156553505090745867157027865590626443877654564623229684438861379519984202400419415320775732) (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78709563653928151478261262673948918074158054739156553505090745867157027865590626443877654564623229684438861379519984202400419415320775732 : Int) * (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) = (-157419127307856302956522525347897836148316109478313107010181491734314055731181252887755309129246459368877722759039968404800838830641551464 : Int) * 1 * 797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) = N3.frac (-157419127307856302956522525347897836148316109478313107010181491734314055731181252887755309129246459368877722759039968404800838830641551464) (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8298538898915788386826186360772580116608124085799150139812796463379767494567464145087202137866591909787167944414365891668150855587021965729862193339332662924273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197034360399 : Int) * (3423762425293122103673068621585728801539976666950000900164953834786689246968195681240033959147273676674645766733370770515744245326235201 : Int) * (8298538898915788386826186360772580116608124085799150139812796463379767494567464145087202137866591909787167944414365891668150855587021965729862193339332662924273 : Int) = (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 2001988895153 * 4145147317753518731286418047231854478084730010778699373436662074613534855372708404666339446379717293332474353477618723547452640032881756721648191041 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) = N3.frac (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199) (8298538898915788386826186360772580116608124085799150139812796463379767494567464145087202137866591909787167944414365891668150855587021965729862193339332662924273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001988895153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197034360399 : Int) * (-197034360399 : Int) * (4007959536315929626893409 : Int) = (38822539177843019439201 : Int) * 2001988895153 * 2001988895153 := rfl
  have hBridge37 : (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) = N3.frac (38822539177843019439201) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P07LogY ^ 2) = (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogY) := pow_two q11EdgeS000G022082P07LogY
  have hBridge39 : (q11EdgeS000G022082P07LogY ^ 2) = N3.frac (38822539177843019439201) (4007959536315929626893409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4007959536315929626893409 - (38822539177843019439201 : Int) * 1) * (4007959536315929626893409 : Int) = (3969136997138086607454208 : Int) * 1 * 4007959536315929626893409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2)) = N3.frac (3969136997138086607454208) (4007959536315929626893409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8298538898915788386826186360772580116608124085799150139812796463379767494567464145087202137866591909787167944414365891668150855587021965729862193339332662924273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4007959536315929626893409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8218156263162397584390231985418289745979426699565511107441015226102713432940410625931493978146467171606233211699539494427754728944732127169005914672691597541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969136997138086607454208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 4007959536315929626893409 * (8218156263162397584390231985418289745979426699565511107441015226102713432940410625931493978146467171606233211699539494427754728944732127169005914672691597541376 : Int) = (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 8298538898915788386826186360772580116608124085799150139812796463379767494567464145087202137866591909787167944414365891668150855587021965729862193339332662924273 * (3969136997138086607454208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))) = N3.frac (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199) (8218156263162397584390231985418289745979426699565511107441015226102713432940410625931493978146467171606233211699539494427754728944732127169005914672691597541376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8218156263162397584390231985418289745979426699565511107441015226102713432940410625931493978146467171606233211699539494427754728944732127169005914672691597541376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * (4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 : Int) = (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 1 * 8218156263162397584390231985418289745979426699565511107441015226102713432940410625931493978146467171606233211699539494427754728944732127169005914672691597541376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2)))) = N3.frac (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199) (4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451238633689 : Int) * 1099511627776 - (902477267377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902477267377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902477267377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902477267377 : Int) = (1 : Int) * 1099511627776 * (902477267377 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) / q11EdgeS000G022082P07LogDown) = N3.frac (1) (902477267377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157419127307856302956522525347897836148316109478313107010181491734314055731181252887755309129246459368877722759039968404800838830641551464 : Int) * 4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 - (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345) * (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) = (-44629863018237312512087844343164839450885377888822518106461715750671572560313925368037042336719396487288718627895402083741879884421996565062469189562064970954553 : Int) * 797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 * 4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) = N3.frac (-44629863018237312512087844343164839450885377888822518106461715750671572560313925368037042336719396487288718627895402083741879884421996565062469189562064970954553) (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44629863018237312512087844343164839450885377888822518106461715750671572560313925368037042336719396487288718627895402083741879884421996565062469189562064970954553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) * (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Int) = (10683146731385675670424402695364479889345637243107423559584663153848413674019921992015418486477421678419487272054634588169401732542355270712509501971951616883137929543786055703 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogK : Rat) * L2.lo)) = N3.frac (10683146731385675670424402695364479889345637243107423559584663153848413674019921992015418486477421678419487272054634588169401732542355270712509501971951616883137929543786055703) (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157419127307856302956522525347897836148316109478313107010181491734314055731181252887755309129246459368877722759039968404800838830641551464 : Int) * 4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 + (674598839625759333791032444455780639557702108801877269476475932432557632375149385948204174333622764328197953868202661337891474737319697923674205199 : Int) * 797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345) * (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) = (-44629863018163106639729010816447825881995242018471170874493509251029160207746344028475775904265094028112020123819300308816377591674828502841364022790460808382663 : Int) * 797148136634964224734184363095547423857714404704312285834809847430989377521772597562640066207313916096064857006204964710266240918378691345 * 4109078131581198792195115992709144872989713349782755553720507613051356716470205312965746989073233585803116605849769747213877364472366063584502957336345798770688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) = N3.frac (-44629863018163106639729010816447825881995242018471170874493509251029160207746344028475775904265094028112020123819300308816377591674828502841364022790460808382663) (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902477267377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44629863018163106639729010816447825881995242018471170874493509251029160207746344028475775904265094028112020123819300308816377591674828502841364022790460808382663 : Int) * 902477267377 + (1 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) * (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) = (-44629863017912685598217549452489823330572707398407285450913120327210626732777120787817167568943091128306420085372614206497817277708863511192647699340308341868743 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 * 902477267377 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) / q11EdgeS000G022082P07LogDown)) = N3.frac (-44629863017912685598217549452489823330572707398407285450913120327210626732777120787817167568943091128306420085372614206497817277708863511192647699340308341868743) (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44629863017912685598217549452489823330572707398407285450913120327210626732777120787817167568943091128306420085372614206497817277708863511192647699340308341868743 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840) * (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Int) = (10683146731416634505463188075528815336073714356260331467410422055225042300174958202927903550715222910871442554926054087038652413469142684306429708544268431552075389742522152937 : Int) * 225999297236965933570731379599002968014434234238051555454627918717824619405861292213116084399027847219171413321737336096763255045980133497147662653499018932387840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) / q11EdgeS000G022082P07LogDown)) + ((q11EdgeS000G022082P07LogK : Rat) * L2.hi)) = N3.frac (10683146731416634505463188075528815336073714356260331467410422055225042300174958202927903550715222910871442554926054087038652413469142684306429708544268431552075389742522152937) (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544994155029 : Int) * 21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 ≤ (10683146731385675670424402695364479889345637243107423559584663153848413674019921992015418486477421678419487272054634588169401732542355270712509501971951616883137929543786055703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3896857360556546350178007222499435823709557743732870132477739854486173159223476806337767594906491425134114881367151560390910811254287365662953626027674943414607171896138006528 rfl
  have hInt115 : (10683146731385675670424402695364479889345637243107423559584663153848413674019921992015418486477421678419487272054634588169401732542355270712509501971951616883137929543786055703 : Int) * 1099511627776 < ((544994155029 : Int)+1) * 21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17656115169519092761410602434693077452813482478249280465535939527630585130672657781247308203035464829745971380547801299178949174667585106828087810501391040585392828103861993471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogK : Rat) * L2.lo))) = N3.frac (544994155029) 1099511627776 := root129_rdn_cert (544994155029 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544994155031 : Int)-1) * 21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 < (10683146731416634505463188075528815336073714356260331467410422055225042300174958202927903550715222910871442554926054087038652413469142684306429708544268431552075389742522152937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16383483938024484676988846978591122472391230843073458169602448459131847269937049480145449641352843954171013128928206280029476228292571478558146545717350366870145899500889178111 rfl
  have hInt119 : (10683146731416634505463188075528815336073714356260331467410422055225042300174958202927903550715222910871442554926054087038652413469142684306429708544268431552075389742522152937 : Int) * 1099511627776 ≤ (544994155031 : Int) * 21552972530075639111588609657192513276523040221982150598013679382116758289896134587585075797941956254880086261914952859569859985921872472491041436529065984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5169488592051154434599762678601390804131809378908692428411230922984911019959085107439626156589112300709073132986746579540383757629300993932894890811715617129854100499110821888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) / q11EdgeS000G022082P07LogDown)) + ((q11EdgeS000G022082P07LogK : Rat) * L2.hi))) = N3.frac (544994155031) 1099511627776 := root129_rup_cert (544994155031 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P07LogPositive.lo = N3.frac (544994155029) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G022082P07LogPositive.hi = N3.frac (544994155031) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544994155029 : Int) * 1099511627776 = (544994155029 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogK : Rat) * L2.lo))) = q11EdgeS000G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544994155031 : Int) * 1099511627776 = (544994155031 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P07LogY * q11EdgeS000G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P07LogY) * q11EdgeS000G022082P07LogP6) / ((1 : Rat) - (q11EdgeS000G022082P07LogY ^ 2))))) + ((q11EdgeS000G022082P07LogUp - q11EdgeS000G022082P07LogDown) / q11EdgeS000G022082P07LogDown)) + ((q11EdgeS000G022082P07LogK : Rat) * L2.hi))) = q11EdgeS000G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P07LogValue : QI := ⟨((544994155029 : Rat) / 1099511627776), ((544994155031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P07LogValue_exact : logI q11EdgeS000G022082P07LogArgument = q11EdgeS000G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P07LogArgument q11EdgeS000G022082P07LogK q11EdgeS000G022082P07LogPositive q11EdgeS000G022082P07LogValue q11EdgeS000G022082P07LogK_exact q11EdgeS000G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07LogArgument = N3.frac (641630744719747303752176746840738427303929) (390857747923126058808822811136729719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390857747923126058808822811136729719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390857747923126058808822811136729719140624 rfl
  have hInt7 : (0 : Int) * 390857747923126058808822811136729719140625 < (641630744719747303752176746840738427303929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641630744719747303752176746840738427303928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P07LogPositive.lo = N3.frac (544994155029) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G022082P07LogPositive.hi = N3.frac (544994155031) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P07LogValue.lo = N3.frac (544994155029) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G022082P07LogValue.hi = N3.frac (544994155031) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544994155029 : Int) * 1099511627776 = (544994155029 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G022082P07LogPositive.lo = q11EdgeS000G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544994155031 : Int) * 1099511627776 = (544994155031 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P07LogPositive.hi = q11EdgeS000G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P07AtanMagnitude : Rat := ((800637595236975530827 : Rat) / 24701939456250000000)
def q11EdgeS000G022082P07AtanReduced : Rat := ((24701939456250000000 : Rat) / 800637595236975530827)
def q11EdgeS000G022082P07AtanRatio : Rat := ((24701939456250000000 : Rat) / 800637595236975530827)
def q11EdgeS000G022082P07AtanDown : Rat := ((16961525303 : Rat) / 549755813888)
def q11EdgeS000G022082P07AtanUp : Rat := ((33923050607 : Rat) / 1099511627776)
def q11EdgeS000G022082P07AtanIndex : Nat := 0
theorem q11EdgeS000G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P07AtanArgument = q11EdgeS000G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P07AtanArgument = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24701939456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24701939456249999999 rfl
  have hInt5 : (0 : Int) * 24701939456250000000 ≤ (800637595236975530827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800637595236975530827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P07AtanMagnitude = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hInt8 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800637595236975530827 : Int) * 24701939456250000000 = (800637595236975530827 : Int) * 24701939456250000000 := rfl
  have hBridge11 : q11EdgeS000G022082P07AtanArgument = q11EdgeS000G022082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P07AtanMagnitude = q11EdgeS000G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P07AtanMagnitude = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24701939456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24701939456249999999 rfl
  have hInt5 : (1 : Int) * 24701939456250000000 < (800637595236975530827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775935655780725530826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24701939456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24701939456250000000 * (800637595236975530827 : Int) = (24701939456250000000 : Int) * 1 * (800637595236975530827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P07AtanMagnitude) = N3.frac (24701939456250000000) (800637595236975530827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P07AtanReduced = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hInt14 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24701939456250000000 : Int) * 800637595236975530827 = (24701939456250000000 : Int) * 800637595236975530827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P07AtanMagnitude) = q11EdgeS000G022082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P07AtanIndex_exact : atIdx q11EdgeS000G022082P07AtanReduced = q11EdgeS000G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P07AtanReduced = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800637595236975530827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800637595236975530826 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24701939456250000000 : Int) * 8 < (1 : Int) * 800637595236975530827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603022079586975530826 rfl
  have hBridge13 : q11EdgeS000G022082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P07AtanIndex]
theorem q11EdgeS000G022082P07AtanRatio_exact : (q11EdgeS000G022082P07AtanReduced - (q11EdgeS000G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P07AtanReduced * ((q11EdgeS000G022082P07AtanIndex : Rat) / 4)) = q11EdgeS000G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P07AtanReduced = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24701939456250000000 : Int) * 1 - (0 : Int) * 800637595236975530827) * (800637595236975530827 : Int) = (24701939456250000000 : Int) * 800637595236975530827 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P07AtanReduced - ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (24701939456250000000) (800637595236975530827) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24701939456250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800637595236975530827 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P07AtanReduced * ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P07AtanReduced * ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24701939456250000000 : Int) * 1 * (800637595236975530827 : Int) = (24701939456250000000 : Int) * 800637595236975530827 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P07AtanReduced - ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P07AtanReduced * ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24701939456250000000) (800637595236975530827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P07AtanRatio = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hInt35 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800637595236975530827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24701939456250000000 : Int) * 800637595236975530827 = (24701939456250000000 : Int) * 800637595236975530827 := rfl
  have hBridge38 : ((q11EdgeS000G022082P07AtanReduced - ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P07AtanReduced * ((q11EdgeS000G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P07AtanDown_exact : rdn q11EdgeS000G022082P07AtanRatio = q11EdgeS000G022082P07AtanDown := by
  have hBridge1 : q11EdgeS000G022082P07AtanRatio = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hInt2 : 0 < (800637595236975530827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33923050606 : Int) * 800637595236975530827 ≤ (24701939456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475572342171965968838 rfl
  have hInt4 : (24701939456250000000 : Int) * 1099511627776 < ((33923050606 : Int)+1) * 800637595236975530827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325065253065009561988 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P07AtanRatio) = N3.frac (33923050606) 1099511627776 := root129_rdn_cert (33923050606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33923050606 : Int) * 549755813888 = (16961525303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P07AtanRatio) = q11EdgeS000G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P07AtanUp_exact : rup q11EdgeS000G022082P07AtanRatio = q11EdgeS000G022082P07AtanUp := by
  have hBridge1 : q11EdgeS000G022082P07AtanRatio = N3.frac (24701939456250000000) (800637595236975530827) := rfl
  have hInt2 : 0 < (800637595236975530827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33923050607 : Int)-1) * 800637595236975530827 < (24701939456250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475572342171965968837 rfl
  have hInt4 : (24701939456250000000 : Int) * 1099511627776 ≤ (33923050607 : Int) * 800637595236975530827 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325065253065009561989 rfl
  have hBridge5 : (rup q11EdgeS000G022082P07AtanRatio) = N3.frac (33923050607) 1099511627776 := root129_rup_cert (33923050607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P07AtanUp = N3.frac (33923050607) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33923050607 : Int) * 1099511627776 = (33923050607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P07AtanRatio) = q11EdgeS000G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P07AtanH0 : Rat := ((8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G022082P07AtanH1 : Rat := ((9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G022082P07AtanH2 : Rat := ((19118642382629969101417354631605450760443867400608783250685810342739707637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G022082P07AtanH3 : Rat := ((9036351447113766271519332593463839100618386972575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G022082P07AtanH4 : Rat := ((3321956763874791447265703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P07AtanP1 : Rat := ((287693340604309241809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G022082P07AtanP2 : Rat := ((82767458228067088702987363855768433592481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G022082P07AtanP3 : Rat := ((23811646550960242421300003663149541971776090711887759193238129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G022082P07AtanP4 : Rat := ((6850452141534830422828159174382370215137271610995599402633281568534563255579735361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G022082P07AtanP5 : Rat := ((1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G022082P07AtanP6 : Rat := ((566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G022082P07AtanH6_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 6 0 = q11EdgeS000G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P07AtanH5_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 5 1 = q11EdgeS000G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-287693340604309241809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH6)) = q11EdgeS000G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 5 0 q11EdgeS000G022082P07AtanH6 q11EdgeS000G022082P07AtanH5 q11EdgeS000G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58903f08d0e33e19 : q11EdgeS000G022082P07AtanH4 = N3.frac (3321956763874791447265703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanH4_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 4 2 = q11EdgeS000G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH4 = N3.frac (3321956763874791447265703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58903f08d0e33e19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-287693340604309241809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-287693340604309241809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH5) = N3.frac (-287693340604309241809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-287693340604309241809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321956763874791447265703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH5)) = N3.frac (3321956763874791447265703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321956763874791447265703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321956763874791447265703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH5)) = q11EdgeS000G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 4 1 q11EdgeS000G022082P07AtanH5 q11EdgeS000G022082P07AtanH4 q11EdgeS000G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e2efc5435780a0c : q11EdgeS000G022082P07AtanH3 = N3.frac (9036351447113766271519332593463839100618386972575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanH3_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 3 3 = q11EdgeS000G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH3 = N3.frac (9036351447113766271519332593463839100618386972575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e2efc5435780a0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH4 = N3.frac (3321956763874791447265703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58903f08d0e33e19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-287693340604309241809 : Int) * (3321956763874791447265703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-955704838742219266566758424023154786099376727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH4) = N3.frac (-955704838742219266566758424023154786099376727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-955704838742219266566758424023154786099376727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036351447113766271519332593463839100618386972575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH4)) = N3.frac (9036351447113766271519332593463839100618386972575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036351447113766271519332593463839100618386972575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036351447113766271519332593463839100618386972575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH4)) = q11EdgeS000G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 3 2 q11EdgeS000G022082P07AtanH4 q11EdgeS000G022082P07AtanH3 q11EdgeS000G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a6536564e8c64076 : q11EdgeS000G022082P07AtanH2 = N3.frac (19118642382629969101417354631605450760443867400608783250685810342739707637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanH2_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 2 4 = q11EdgeS000G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH2 = N3.frac (19118642382629969101417354631605450760443867400608783250685810342739707637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6536564e8c64076
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH3 = N3.frac (9036351447113766271519332593463839100618386972575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e2efc5435780a0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-287693340604309241809 : Int) * (9036351447113766271519332593463839100618386972575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2599698134694743470357723725292758750121334049505656044941361126388175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH3) = N3.frac (-2599698134694743470357723725292758750121334049505656044941361126388175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2599698134694743470357723725292758750121334049505656044941361126388175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118642382629969101417354631605450760443867400608783250685810342739707637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH3)) = N3.frac (19118642382629969101417354631605450760443867400608783250685810342739707637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118642382629969101417354631605450760443867400608783250685810342739707637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118642382629969101417354631605450760443867400608783250685810342739707637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH3)) = q11EdgeS000G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 2 3 q11EdgeS000G022082P07AtanH3 q11EdgeS000G022082P07AtanH2 q11EdgeS000G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_811751c6c60c7e45 : q11EdgeS000G022082P07AtanH1 = N3.frac (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanH1_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 1 5 = q11EdgeS000G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH1 = N3.frac (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_811751c6c60c7e45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH2 = N3.frac (19118642382629969101417354631605450760443867400608783250685810342739707637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6536564e8c64076
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-287693340604309241809 : Int) * (19118642382629969101417354631605450760443867400608783250685810342739707637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5500306094877946077548087387009660296177600552473774883891483539357291668207840729953796995333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH2) = N3.frac (-5500306094877946077548087387009660296177600552473774883891483539357291668207840729953796995333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5500306094877946077548087387009660296177600552473774883891483539357291668207840729953796995333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH2)) = N3.frac (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH2)) = q11EdgeS000G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 1 4 q11EdgeS000G022082P07AtanH2 q11EdgeS000G022082P07AtanH1 q11EdgeS000G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c12d78f296f86e2 : q11EdgeS000G022082P07AtanH0 = N3.frac (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanH0_exact : hsum (-q11EdgeS000G022082P07AtanDown ^ 2) 0 6 = q11EdgeS000G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge8 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (-287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P07AtanH0 = N3.frac (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c12d78f296f86e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P07AtanH1 = N3.frac (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_811751c6c60c7e45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-287693340604309241809 : Int) * (9631472453626415589728116250995149294258993193673830714525612645502298111756166515818957181175547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2770910485122166429192199573720008364352702788675704842205184151870381822361541276414579963424285461622210654900844523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH1) = N3.frac (-2770910485122166429192199573720008364352702788675704842205184151870381822361541276414579963424285461622210654900844523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2770910485122166429192199573720008364352702788675704842205184151870381822361541276414579963424285461622210654900844523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH1)) = N3.frac (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P07AtanDown ^ 2)) * q11EdgeS000G022082P07AtanH1)) = q11EdgeS000G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P07AtanDown ^ 2) 0 5 q11EdgeS000G022082P07AtanH1 q11EdgeS000G022082P07AtanH0 q11EdgeS000G022082P07AtanH1_exact hBridge33
theorem q11EdgeS000G022082P07AtanP0_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5dcb2d5b8db3af2 : q11EdgeS000G022082P07AtanP1 = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP1_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP1 = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5dcb2d5b8db3af2
  have hBridge2 : q11EdgeS000G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP0 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287693340604309241809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (287693340604309241809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP0 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 0 q11EdgeS000G022082P07AtanP0 q11EdgeS000G022082P07AtanP1 q11EdgeS000G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf65ead2346ea6e0 : q11EdgeS000G022082P07AtanP2 = N3.frac (82767458228067088702987363855768433592481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP2_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP2 = N3.frac (82767458228067088702987363855768433592481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf65ead2346ea6e0
  have hBridge2 : q11EdgeS000G022082P07AtanP1 = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5dcb2d5b8db3af2
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287693340604309241809 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (82767458228067088702987363855768433592481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP1 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (82767458228067088702987363855768433592481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82767458228067088702987363855768433592481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (82767458228067088702987363855768433592481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP1 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 1 q11EdgeS000G022082P07AtanP1 q11EdgeS000G022082P07AtanP2 q11EdgeS000G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98558f217687f2e8 : q11EdgeS000G022082P07AtanP3 = N3.frac (23811646550960242421300003663149541971776090711887759193238129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP3_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP3 = N3.frac (23811646550960242421300003663149541971776090711887759193238129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98558f217687f2e8
  have hBridge2 : q11EdgeS000G022082P07AtanP2 = N3.frac (82767458228067088702987363855768433592481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf65ead2346ea6e0
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82767458228067088702987363855768433592481 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23811646550960242421300003663149541971776090711887759193238129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP2 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (23811646550960242421300003663149541971776090711887759193238129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23811646550960242421300003663149541971776090711887759193238129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23811646550960242421300003663149541971776090711887759193238129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP2 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 2 q11EdgeS000G022082P07AtanP2 q11EdgeS000G022082P07AtanP3 q11EdgeS000G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e043c4a95427b66 : q11EdgeS000G022082P07AtanP4 = N3.frac (6850452141534830422828159174382370215137271610995599402633281568534563255579735361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP4_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP4 = N3.frac (6850452141534830422828159174382370215137271610995599402633281568534563255579735361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e043c4a95427b66
  have hBridge2 : q11EdgeS000G022082P07AtanP3 = N3.frac (23811646550960242421300003663149541971776090711887759193238129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98558f217687f2e8
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23811646550960242421300003663149541971776090711887759193238129 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6850452141534830422828159174382370215137271610995599402633281568534563255579735361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP3 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (6850452141534830422828159174382370215137271610995599402633281568534563255579735361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6850452141534830422828159174382370215137271610995599402633281568534563255579735361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6850452141534830422828159174382370215137271610995599402633281568534563255579735361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP3 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 3 q11EdgeS000G022082P07AtanP3 q11EdgeS000G022082P07AtanP4 q11EdgeS000G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0fab9aaa3eff726 : q11EdgeS000G022082P07AtanP5 = N3.frac (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP5_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP5 = N3.frac (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d0fab9aaa3eff726
  have hBridge2 : q11EdgeS000G022082P07AtanP4 = N3.frac (6850452141534830422828159174382370215137271610995599402633281568534563255579735361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e043c4a95427b66
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6850452141534830422828159174382370215137271610995599402633281568534563255579735361 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP4 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP4 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 4 q11EdgeS000G022082P07AtanP4 q11EdgeS000G022082P07AtanP5 q11EdgeS000G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03bd7fa03a64e79d : q11EdgeS000G022082P07AtanP6 = N3.frac (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanP6_exact : (q11EdgeS000G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P07AtanP6 = N3.frac (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03bd7fa03a64e79d
  have hBridge2 : q11EdgeS000G022082P07AtanP5 = N3.frac (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d0fab9aaa3eff726
  have hBridge3 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16961525303 : Int) * (16961525303 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (287693340604309241809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P07AtanDown ^ 2) = (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanDown) := pow_two q11EdgeS000G022082P07AtanDown
  have hBridge10 : (q11EdgeS000G022082P07AtanDown ^ 2) = N3.frac (287693340604309241809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1970829461248099630376799089314378280475537788820453539543224232252959111189743894512536304750776908049 : Int) * (287693340604309241809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P07AtanP5 * (q11EdgeS000G022082P07AtanDown ^ 2)) = N3.frac (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P07AtanP5 * (q11EdgeS000G022082P07AtanDown ^ 2)) = q11EdgeS000G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P07AtanDown ^ 2) 5 q11EdgeS000G022082P07AtanP5 q11EdgeS000G022082P07AtanP6 q11EdgeS000G022082P07AtanP5_exact hBridge19
def q11EdgeS000G022082P07AtanSeries : QI := ⟨((582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Rat) / (45045 * 2 ^ 507)), ((582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P07AtanShifted : QI := ⟨((582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Rat) / (45045 * 2 ^ 507)), ((582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G022082P07AtanPositive : QI := ⟨((554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G022082P07AtanValue : QI := ⟨((1693196533183 : Rat) / 1099511627776), ((1693196533185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6a0ea80c07b42c8b : q11EdgeS000G022082P07AtanSeries.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf25327093f470bb : q11EdgeS000G022082P07AtanSeries.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanSeries_exact : atser q11EdgeS000G022082P07AtanRatio = q11EdgeS000G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P07AtanRatio q11EdgeS000G022082P07AtanDown q11EdgeS000G022082P07AtanUp q11EdgeS000G022082P07AtanH0 q11EdgeS000G022082P07AtanP6 q11EdgeS000G022082P07AtanSeries
    q11EdgeS000G022082P07AtanDown_exact q11EdgeS000G022082P07AtanUp_exact q11EdgeS000G022082P07AtanH0_exact q11EdgeS000G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07AtanDown = N3.frac (16961525303) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G022082P07AtanUp = N3.frac (33923050607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P07AtanH0 = N3.frac (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c12d78f296f86e2
  have hBridge7 : q11EdgeS000G022082P07AtanP6 = N3.frac (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03bd7fa03a64e79d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16961525303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16961525303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16961525303 : Int) * (8735017983627317543685807733034127789050130277829741748242008361173660878224859883910813104719854607043655612475538671637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (148159228551454786239242635745851427456509231042855584588762280585584611763152162644582899071009802643852086696621811647525983931011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) = N3.frac (148159228551454786239242635745851427456509231042855584588762280585584611763152162644582899071009802643852086696621811647525983931011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16961525303 : Int) * (566994511467856808777545822988908400181357867078360328239628888658665767557670639136671902214766566241018251666796499420641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) = N3.frac (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat)) = N3.frac (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((148159228551454786239242635745851427456509231042855584588762280585584611763152162644582899071009802643852086696621811647525983931011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) - ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat))) = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((148159228551454786239242635745851427456509231042855584588762280585584611763152162644582899071009802643852086696621811647525983931011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9617091752924176933261175974868328918025351251347719391187850842313729146649347057456842544624904853535456672131190749875027161979223 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (582118929632625597795972986564795948486184948121965191231474186627428241270545300562652492321568797637675080354591550403184215613286349240034306832241785487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) + ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat))) = N3.frac (582118929632625597795972986564795948486184948121965191231474186627428241270545300562652492321568797637675080354591550403184215613286349240034306832241785487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33923050607 : Int) * 549755813888 - (16961525303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G022082P07AtanUp - q11EdgeS000G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((582118929632625597795972986564795948486184948121965191231474186627428241270545300562652492321568797637675080354591550403184215613286349240034306832241785487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) + ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P07AtanUp - q11EdgeS000G022082P07AtanDown)) = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P07AtanSeries.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a0ea80c07b42c8b
  have hBridge52 : q11EdgeS000G022082P07AtanSeries.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf25327093f470bb
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) - ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat))) = q11EdgeS000G022082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanH0) + ((q11EdgeS000G022082P07AtanDown * q11EdgeS000G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P07AtanUp - q11EdgeS000G022082P07AtanDown)) = q11EdgeS000G022082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_31d4fbcd651ae517 : q11EdgeS000G022082P07AtanShifted.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_541f6adb3245856e : q11EdgeS000G022082P07AtanShifted.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanShifted_exact : atanS q11EdgeS000G022082P07AtanReduced = q11EdgeS000G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P07AtanReduced q11EdgeS000G022082P07AtanRatio q11EdgeS000G022082P07AtanIndex q11EdgeS000G022082P07AtanSeries q11EdgeS000G022082P07AtanShifted
    q11EdgeS000G022082P07AtanIndex_exact q11EdgeS000G022082P07AtanRatio_exact q11EdgeS000G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07AtanSeries.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a0ea80c07b42c8b
  have hBridge5 : q11EdgeS000G022082P07AtanSeries.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf25327093f470bb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P07AtanSeries.lo) = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P07AtanSeries.hi) = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P07AtanShifted.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31d4fbcd651ae517
  have hBridge17 : q11EdgeS000G022082P07AtanShifted.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_541f6adb3245856e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P07AtanSeries.lo) = q11EdgeS000G022082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P07AtanSeries.hi) = q11EdgeS000G022082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_426c069973417f79 : q11EdgeS000G022082P07AtanPositive.lo = N3.frac (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22f9e1913391a0d4 : q11EdgeS000G022082P07AtanPositive.hi = N3.frac (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P07AtanPositive_exact : atanP q11EdgeS000G022082P07AtanMagnitude = q11EdgeS000G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P07AtanMagnitude q11EdgeS000G022082P07AtanReduced q11EdgeS000G022082P07AtanShifted q11EdgeS000G022082P07AtanPositive
    q11EdgeS000G022082P07AtanReduced_exact q11EdgeS000G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07AtanMagnitude = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24701939456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24701939456249999999 rfl
  have hInt7 : (1 : Int) * 24701939456250000000 < (800637595236975530827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775935655780725530826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P07AtanShifted.lo = N3.frac (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31d4fbcd651ae517
  have hBridge24 : q11EdgeS000G022082P07AtanShifted.hi = N3.frac (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_541f6adb3245856e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (582118929649791023021679025390794977687360872956248101794992695598430527067215816917039252863355807941934723401575730592681745072310452519388987107097967247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P07AtanShifted.hi) = N3.frac (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (582118929632625597729326540717031402338684998616127671829558502455588545889613494225418349335288822529499161520340959768183500875417197343400368599725770097 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P07AtanShifted.lo) = N3.frac (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P07AtanPositive.lo = N3.frac (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_426c069973417f79
  have hBridge46 : q11EdgeS000G022082P07AtanPositive.hi = N3.frac (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22f9e1913391a0d4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P07AtanShifted.hi) = q11EdgeS000G022082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P07AtanShifted.lo) = q11EdgeS000G022082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P07AtanValue_exact : atanI q11EdgeS000G022082P07AtanArgument = q11EdgeS000G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P07AtanArgument q11EdgeS000G022082P07AtanMagnitude q11EdgeS000G022082P07AtanPositive q11EdgeS000G022082P07AtanValue
    q11EdgeS000G022082P07AtanMagnitude_exact q11EdgeS000G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07AtanArgument = N3.frac (800637595236975530827) (24701939456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24701939456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24701939456249999999 rfl
  have hInt7 : (0 : Int) * 24701939456250000000 ≤ (800637595236975530827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800637595236975530827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P07AtanPositive.lo = N3.frac (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_426c069973417f79
  have hBridge10 : q11EdgeS000G022082P07AtanPositive.hi = N3.frac (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22f9e1913391a0d4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693196533183 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45399433691932043714384382199231716350588892416860641850868785344109925928412579108474109251067493966337560844939269032338747971565174432932963059723345742201263275114496 rfl
  have hInt13 : (554360170035927678057550827374971676772733938767940862508799909258699787717613264053763892368173599280567390706552052121208413137743885604890896626005728936322416253226221 : Int) * 1099511627776 < ((1693196533183 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314585624737466663645830778673813214830071852124179039404685071286481741207936457328823013084919695386352113682711959968174414433487090044818949843751854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P07AtanPositive.lo) = N3.frac (1693196533183) 1099511627776 := root129_rdn_cert (1693196533183 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693196533185 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45399437068648103583428730535152074976827235124694414582001623682740002887527026683447800785989413004209918103964257190283657956667566431369541942855487210190240871350271 rfl
  have hInt17 : (554360170036255082563980888864662073464836602141354404691814918630644373277089319826243726457793389686227149822131271874286296404884652873092708243911960205572442907587347 : Int) * 1099511627776 ≤ (1693196533185 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314585621360750603776786430337892856203833509416345266673552232947851664248822009753849321549997776348479756423686971810229504448384698046382370960619712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G022082P07AtanPositive.hi) = N3.frac (1693196533185) 1099511627776 := root129_rup_cert (1693196533185 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P07AtanValue.lo = N3.frac (1693196533183) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G022082P07AtanValue.hi = N3.frac (1693196533185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693196533183 : Int) * 1099511627776 = (1693196533183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P07AtanPositive.lo) = q11EdgeS000G022082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693196533185 : Int) * 1099511627776 = (1693196533185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P07AtanPositive.hi) = q11EdgeS000G022082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P07 : EV := ⟨⟨((-992206372529 : Rat) / 1099511627776), ((-992206372527 : Rat) / 1099511627776)⟩, ⟨((544994155029 : Rat) / 2199023255552), ((544994155031 : Rat) / 2199023255552)⟩, ⟨((1693196533183 : Rat) / 1099511627776), ((1693196533185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G022082P07AtU_exact : edge q11EdgeS000G022082P07U q11EdgeS000G022082Y = q11EdgeS000G022082P07 := by
  refine q11Edge082_exact q11EdgeS000G022082P07U q11EdgeS000G022082Y q11EdgeS000G022082P07LogArgument q11EdgeS000G022082P07AtanArgument q11EdgeS000G022082P07LogValue q11EdgeS000G022082P07AtanValue q11EdgeS000G022082P07
    q11EdgeS000G022082P07LogArgument_exact q11EdgeS000G022082P07AtanArgument_exact q11EdgeS000G022082P07LogValue_exact q11EdgeS000G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P07U = N3.frac (800637595236975530827) (625186170610903755625) := rfl
  have hBridge5 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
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
  have hInt17 : 0 < (625186170610903755625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625186170610903755624 rfl
  have hInt18 : (0 : Int) * 625186170610903755625 ≤ (800637595236975530827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800637595236975530827 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P07LogValue.lo = N3.frac (544994155029) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G022082P07LogValue.hi = N3.frac (544994155031) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544994155029 : Int) * (2199023255552 : Int) = (544994155029 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) = N3.frac (544994155029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544994155031 : Int) * (2199023255552 : Int) = (544994155031 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) = N3.frac (544994155031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P07AtanValue.lo = N3.frac (1693196533183) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G022082P07AtanValue.hi = N3.frac (1693196533185) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544994155029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654029100523 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654029100523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800637595236975530827 : Int) * (-1654029100523 : Int) * (1374798928222877681363430932480000 : Int) = (-1324277881494712386284743268322521 : Int) * 625186170610903755625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1324277881494712386284743268322521) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (1693196533183 : Int) * (8592493301392985508521443328 : Int) = (522815478127735751271796875 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.lo) = N3.frac (522815478127735751271796875) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1324277881494712386284743268322521 : Int) * 8592493301392985508521443328 + (522815478127735751271796875 : Int) * 1374798928222877681363430932480000) * (1374798928222877681363430932480000 : Int) = (-1240627404994274666081255768322521 : Int) * 1374798928222877681363430932480000 * 8592493301392985508521443328 := rfl
  have hBridge57 : ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.lo)) = N3.frac (-1240627404994274666081255768322521) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544994155031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654029100521 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654029100521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625186170610903755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800637595236975530827 : Int) * (-1654029100521 : Int) * (1374798928222877681363430932480000 : Int) = (-1324277881493111111094269317260867 : Int) * 625186170610903755625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1324277881493111111094269317260867) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (1693196533185 : Int) * (8592493301392985508521443328 : Int) = (522815478128353299758203125 : Int) * 1000297872977446009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.hi) = N3.frac (522815478128353299758203125) (8592493301392985508521443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592493301392985508521443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1324277881493111111094269317260867 : Int) * 8592493301392985508521443328 + (522815478128353299758203125 : Int) * 1374798928222877681363430932480000) * (1374798928222877681363430932480000 : Int) = (-1240627404992574583132956817260867 : Int) * 1374798928222877681363430932480000 * 8592493301392985508521443328 := rfl
  have hBridge77 : ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.hi)) = N3.frac (-1240627404992574583132956817260867) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374798928222877681363430932480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-992206372529 : Int) * 1374798928222877681363430932480000 ≤ (-1240627404994274666081255768322521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8774591843727519328124171976704 rfl
  have hInt80 : (-1240627404994274666081255768322521 : Int) * 1099511627776 < ((-992206372529 : Int)+1) * 1374798928222877681363430932480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366024336379150162035306760503295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.lo))) = N3.frac (-992206372529) 1099511627776 := root129_rdn_cert (-992206372529 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374798928222877681363430932480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-992206372527 : Int)-1) * 1374798928222877681363430932480000 < (-1240627404992574583132956817260867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503236633459250770037246114398207 rfl
  have hInt84 : (-1240627404992574583132956817260867 : Int) * 1099511627776 ≤ (-992206372527 : Int) * 1374798928222877681363430932480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 871562294763626911326184818081792 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.hi))) = N3.frac (-992206372527) 1099511627776 := root129_rup_cert (-992206372527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P07.g.lo = N3.frac (-992206372529) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-992206372529 : Int) * 1099511627776 = (-992206372529 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.lo))) = q11EdgeS000G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P07.g.hi = N3.frac (-992206372527) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-992206372527 : Int) * 1099511627776 = (-992206372527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P07AtanValue.hi))) = q11EdgeS000G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P07.l.lo = N3.frac (544994155029) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544994155029 : Int) * 2199023255552 = (544994155029 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.lo) = q11EdgeS000G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P07.l.hi = N3.frac (544994155031) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544994155031 : Int) * 2199023255552 = (544994155031 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P07LogValue.hi) = q11EdgeS000G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P07.a.lo = N3.frac (1693196533183) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693196533183 : Int) * 1099511627776 = (1693196533183 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G022082P07AtanValue.lo = q11EdgeS000G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P07.a.hi = N3.frac (1693196533185) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693196533185 : Int) * 1099511627776 = (1693196533185 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G022082P07AtanValue.hi = q11EdgeS000G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P07_exact : edge (q11EdgeS000G022082X - pinnedEdge 7) q11EdgeS000G022082Y = q11EdgeS000G022082P07 := by
  rw [q11EdgeS000G022082P07U_exact]
  exact q11EdgeS000G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
