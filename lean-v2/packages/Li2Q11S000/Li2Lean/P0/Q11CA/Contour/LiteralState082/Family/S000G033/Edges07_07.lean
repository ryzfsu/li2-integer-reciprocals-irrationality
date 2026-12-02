/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G033.Coordinates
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
def q11EdgeS000G033082P07U : Rat := ((200087149067575209467 : Rat) / 156353200229316805625)
def q11EdgeS000G033082P07LogArgument : Rat := ((40119428522390103699298353725508926424089 : Rat) / 24446323221948832799079697342054031640625)
def q11EdgeS000G033082P07AtanArgument : Rat := ((200087149067575209467 : Rat) / 9195721853125000000)
theorem q11EdgeS000G033082P07U_exact : q11EdgeS000G033082X - pinnedEdge 7 = q11EdgeS000G033082P07U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (36 : Int) * 1250825601834534445000) * (156353200229316805625 : Int) = (200087149067575209467 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 7) = N3.frac (200087149067575209467) (156353200229316805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P07U = N3.frac (200087149067575209467) (156353200229316805625) := rfl
  have hInt9 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200087149067575209467 : Int) * 156353200229316805625 = (200087149067575209467 : Int) * 156353200229316805625 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 7) = q11EdgeS000G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P07LogArgument_exact : q11EdgeS000G033082P07U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P07LogArgument := by
  have hBridge1 : q11EdgeS000G033082P07U = N3.frac (200087149067575209467) (156353200229316805625) := rfl
  have hInt2 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200087149067575209467 : Int) * (200087149067575209467 : Int) * (24446323221948832799079697342054031640625 : Int) = (40034867221990063015226088100508926424089 : Int) * 156353200229316805625 * 156353200229316805625 := rfl
  have hBridge6 : (q11EdgeS000G033082P07U * q11EdgeS000G033082P07U) = N3.frac (40034867221990063015226088100508926424089) (24446323221948832799079697342054031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07U ^ 2) = (q11EdgeS000G033082P07U * q11EdgeS000G033082P07U) := pow_two q11EdgeS000G033082P07U
  have hBridge8 : (q11EdgeS000G033082P07U ^ 2) = N3.frac (40034867221990063015226088100508926424089) (24446323221948832799079697342054031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40034867221990063015226088100508926424089 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 24446323221948832799079697342054031640625) * (24446323221948832799079697342054031640625 : Int) = (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P07U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P07LogArgument = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := rfl
  have hInt23 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 = (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 := rfl
  have hBridge26 : ((q11EdgeS000G033082P07U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P07AtanArgument_exact : q11EdgeS000G033082P07U / q11EdgeS000G033082Y = q11EdgeS000G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P07U = N3.frac (200087149067575209467) (156353200229316805625) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200087149067575209467 : Int) * 250165120366906889 * (9195721853125000000 : Int) = (200087149067575209467 : Int) * 156353200229316805625 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P07U / q11EdgeS000G033082Y) = N3.frac (200087149067575209467) (9195721853125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P07AtanArgument = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hInt10 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200087149067575209467 : Int) * 9195721853125000000 = (200087149067575209467 : Int) * 9195721853125000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P07U / q11EdgeS000G033082Y) = q11EdgeS000G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P07LogK : Int := 1
def q11EdgeS000G033082P07LogDown : Rat := ((451108513943 : Rat) / 549755813888)
def q11EdgeS000G033082P07LogUp : Rat := ((902217027887 : Rat) / 1099511627776)
def q11EdgeS000G033082P07LogY : Rat := ((-98647299945 : Rat) / 1000864327831)
theorem q11EdgeS000G033082P07LogK_exact : logRed q11EdgeS000G033082P07LogArgument = q11EdgeS000G033082P07LogK := by
  have hBridge1 : q11EdgeS000G033082P07LogArgument = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := rfl
  have hInt2 : (24446323221948832799079697342054031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (615327501027205777870020422554122043184 : Int) * 40119428522390103699298353725508926424089 + (-1009828245793516875141475699604394072543 : Int) * 24446323221948832799079697342054031640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P07LogArgument.num = (40119428522390103699298353725508926424089 : Int) ∧ q11EdgeS000G033082P07LogArgument.den = (24446323221948832799079697342054031640625 : Nat) := N3.canonical hInt2 (615327501027205777870020422554122043184) (-1009828245793516875141475699604394072543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40119428522390103699298353725508926424089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40119428522390103699298353725508926424089 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40119428522390103699298353725508926424089 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24446323221948832799079697342054031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24446323221948832799079697342054031640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24446323221948832799079697342054031640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40119428522390103699298353725508926424089 : Int) * 1 * (24446323221948832799079697342054031640625 : Int) = (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P07LogArgument / pow2z (0 : Int)) = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24446323221948832799079697342054031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24446323221948832799079697342054031640624 rfl
  have hInt41 : (4 : Int) * 24446323221948832799079697342054031640625 < (40119428522390103699298353725508926424089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22572992679374979901576271808310652709766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40119428522390103699298353725508926424089 : Int) - (Nat.log2 24446323221948832799079697342054031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G033082P07LogDown_exact : rdn (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK) = q11EdgeS000G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogArgument = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := rfl
  have hInt10 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48892646443897665598159394684108063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40119428522390103699298353725508926424089 : Int) * 1 * (48892646443897665598159394684108063281250 : Int) = (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK) = N3.frac (40119428522390103699298353725508926424089) (48892646443897665598159394684108063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48892646443897665598159394684108063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902217027886 : Int) * 48892646443897665598159394684108063281250 ≤ (40119428522390103699298353725508926424089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666482984094669826548896111331376958564 rfl
  have hInt18 : (40119428522390103699298353725508926424089 : Int) * 1099511627776 < ((902217027886 : Int)+1) * 48892646443897665598159394684108063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47226163459802995771610498572776686322685 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK)) = N3.frac (902217027886) 1099511627776 := root129_rdn_cert (902217027886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P07LogDown = N3.frac (451108513943) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902217027886 : Int) * 549755813888 = (451108513943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK)) = q11EdgeS000G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P07LogUp_exact : rup (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK) = q11EdgeS000G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogArgument = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := rfl
  have hInt10 : (24446323221948832799079697342054031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48892646443897665598159394684108063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40119428522390103699298353725508926424089 : Int) * 1 * (48892646443897665598159394684108063281250 : Int) = (40119428522390103699298353725508926424089 : Int) * 24446323221948832799079697342054031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK) = N3.frac (40119428522390103699298353725508926424089) (48892646443897665598159394684108063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48892646443897665598159394684108063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902217027887 : Int)-1) * 48892646443897665598159394684108063281250 < (40119428522390103699298353725508926424089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666482984094669826548896111331376958563 rfl
  have hInt18 : (40119428522390103699298353725508926424089 : Int) * 1099511627776 ≤ (902217027887 : Int) * 48892646443897665598159394684108063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47226163459802995771610498572776686322686 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK)) = N3.frac (902217027887) 1099511627776 := root129_rup_cert (902217027887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P07LogUp = N3.frac (902217027887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902217027887 : Int) * 1099511627776 = (902217027887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P07LogArgument / pow2z q11EdgeS000G033082P07LogK)) = q11EdgeS000G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P07LogY_exact : logCoordinate q11EdgeS000G033082P07LogDown = q11EdgeS000G033082P07LogY := by
  have hBridge1 : q11EdgeS000G033082P07LogDown = N3.frac (451108513943) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451108513943 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98647299945 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P07LogDown - (1 : Rat)) = N3.frac (-98647299945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451108513943 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000864327831 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P07LogDown + (1 : Rat)) = N3.frac (1000864327831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98647299945 : Int) * 549755813888 * (1000864327831 : Int) = (-98647299945 : Int) * 549755813888 * (1000864327831 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P07LogDown - (1 : Rat)) / (q11EdgeS000G033082P07LogDown + (1 : Rat))) = N3.frac (-98647299945) (1000864327831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P07LogDown = ((q11EdgeS000G033082P07LogDown - (1 : Rat)) / (q11EdgeS000G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P07LogDown = N3.frac (-98647299945) (1000864327831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt23 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98647299945 : Int) * 1000864327831 = (-98647299945 : Int) * 1000864327831 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P07LogDown = q11EdgeS000G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P07LogH0 : Rat := ((77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652 : Rat) / 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677)
def q11EdgeS000G033082P07LogH1 : Rat := ((77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037 : Rat) / 232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271)
def q11EdgeS000G033082P07LogH2 : Rat := ((77941347303843282118725252256056782422175447974196708040915863595741410912 : Rat) / 387000916551289799998840851179321128741167487011949401064997365320061835185)
def q11EdgeS000G033082P07LogH3 : Rat := ((11122143219688521223059409234187074335564526756631 : Rat) / 77266558313789670541074135575339933565086938849517)
def q11EdgeS000G033082P07LogH4 : Rat := ((11106605038048543025837396 : Rat) / 99171210869735344675291539)
def q11EdgeS000G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P07LogP1 : Rat := ((9731289786438797003025 : Rat) / 1001729402724599441164561)
def q11EdgeS000G033082P07LogP2 : Rat := ((94698000907648047383521730015163721859150625 : Rat) / 1003461796282982734299664098381038098247882322721)
def q11EdgeS000G033082P07LogP3 : Rat := ((921533689028767371776843728998994879546314436654516225422055640625 : Rat) / 1005197185847505974022963249816418516210824641589478963805187961870290481)
def q11EdgeS000G033082P07LogP4 : Rat := ((8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625 : Rat) / 1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841)
def q11EdgeS000G033082P07LogP5 : Rat := ((87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625 : Rat) / 1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801)
def q11EdgeS000G033082P07LogP6 : Rat := ((849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625 : Rat) / 1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361)
theorem q11EdgeS000G033082P07LogH6_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 6 0 = q11EdgeS000G033082P07LogH6 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P07LogH5_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 5 1 = q11EdgeS000G033082P07LogH5 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001729402724599441164561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH6)) = q11EdgeS000G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 5 0 q11EdgeS000G033082P07LogH6 q11EdgeS000G033082P07LogH5 q11EdgeS000G033082P07LogH6_exact hBridge32
theorem q11EdgeS000G033082P07LogH4_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 4 2 = q11EdgeS000G033082P07LogH4 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH4 = N3.frac (11106605038048543025837396) (99171210869735344675291539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11019023429970593852810171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (1 : Int) * (11019023429970593852810171 : Int) = (9731289786438797003025 : Int) * 1001729402724599441164561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH5) = N3.frac (9731289786438797003025) (11019023429970593852810171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11019023429970593852810171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99171210869735344675291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11019023429970593852810171 + (9731289786438797003025 : Int) * 9) * (99171210869735344675291539 : Int) = (11106605038048543025837396 : Int) * 9 * 11019023429970593852810171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH5)) = N3.frac (11106605038048543025837396) (99171210869735344675291539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99171210869735344675291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99171210869735344675291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11106605038048543025837396 : Int) * 99171210869735344675291539 = (11106605038048543025837396 : Int) * 99171210869735344675291539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH5)) = q11EdgeS000G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 4 1 q11EdgeS000G033082P07LogH5 q11EdgeS000G033082P07LogH4 q11EdgeS000G033082P07LogH5_exact hBridge32
theorem q11EdgeS000G033082P07LogH3_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 3 3 = q11EdgeS000G033082P07LogH3 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH3 = N3.frac (11122143219688521223059409234187074335564526756631) (77266558313789670541074135575339933565086938849517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH4 = N3.frac (11106605038048543025837396) (99171210869735344675291539) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99171210869735344675291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11038079759112810077296305082191419080726705549931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (11106605038048543025837396 : Int) * (11038079759112810077296305082191419080726705549931 : Int) = (12009065796530163680443450285093607833974458100 : Int) * 1001729402724599441164561 * 99171210869735344675291539 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH4) = N3.frac (12009065796530163680443450285093607833974458100) (11038079759112810077296305082191419080726705549931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11038079759112810077296305082191419080726705549931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77266558313789670541074135575339933565086938849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11038079759112810077296305082191419080726705549931 + (12009065796530163680443450285093607833974458100 : Int) * 7) * (77266558313789670541074135575339933565086938849517 : Int) = (11122143219688521223059409234187074335564526756631 : Int) * 7 * 11038079759112810077296305082191419080726705549931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH4)) = N3.frac (11122143219688521223059409234187074335564526756631) (77266558313789670541074135575339933565086938849517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77266558313789670541074135575339933565086938849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77266558313789670541074135575339933565086938849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11122143219688521223059409234187074335564526756631 : Int) * 77266558313789670541074135575339933565086938849517 = (11122143219688521223059409234187074335564526756631 : Int) * 77266558313789670541074135575339933565086938849517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH4)) = q11EdgeS000G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 3 2 q11EdgeS000G033082P07LogH4 q11EdgeS000G033082P07LogH3 q11EdgeS000G033082P07LogH4_exact hBridge32
theorem q11EdgeS000G033082P07LogH2_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 2 4 = q11EdgeS000G033082P07LogH2 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH2 = N3.frac (77941347303843282118725252256056782422175447974196708040915863595741410912) (387000916551289799998840851179321128741167487011949401064997365320061835185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH3 = N3.frac (11122143219688521223059409234187074335564526756631) (77266558313789670541074135575339933565086938849517) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77266558313789670541074135575339933565086938849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77400183310257959999768170235864225748233497402389880212999473064012367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (11122143219688521223059409234187074335564526756631 : Int) * (77400183310257959999768170235864225748233497402389880212999473064012367037 : Int) = (108232798717064423791416404038511334788390114361365565583278106345808775 : Int) * 1001729402724599441164561 * 77266558313789670541074135575339933565086938849517 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH3) = N3.frac (108232798717064423791416404038511334788390114361365565583278106345808775) (77400183310257959999768170235864225748233497402389880212999473064012367037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77400183310257959999768170235864225748233497402389880212999473064012367037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387000916551289799998840851179321128741167487011949401064997365320061835185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77400183310257959999768170235864225748233497402389880212999473064012367037 + (108232798717064423791416404038511334788390114361365565583278106345808775 : Int) * 5) * (387000916551289799998840851179321128741167487011949401064997365320061835185 : Int) = (77941347303843282118725252256056782422175447974196708040915863595741410912 : Int) * 5 * 77400183310257959999768170235864225748233497402389880212999473064012367037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH3)) = N3.frac (77941347303843282118725252256056782422175447974196708040915863595741410912) (387000916551289799998840851179321128741167487011949401064997365320061835185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387000916551289799998840851179321128741167487011949401064997365320061835185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387000916551289799998840851179321128741167487011949401064997365320061835185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77941347303843282118725252256056782422175447974196708040915863595741410912 : Int) * 387000916551289799998840851179321128741167487011949401064997365320061835185 = (77941347303843282118725252256056782422175447974196708040915863595741410912 : Int) * 387000916551289799998840851179321128741167487011949401064997365320061835185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH3)) = q11EdgeS000G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 2 3 q11EdgeS000G033082P07LogH3 q11EdgeS000G033082P07LogH2 q11EdgeS000G033082P07LogH3_exact hBridge32
theorem q11EdgeS000G033082P07LogH1_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 1 5 = q11EdgeS000G033082P07LogH1 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH1 = N3.frac (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037) (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH2 = N3.frac (77941347303843282118725252256056782422175447974196708040915863595741410912) (387000916551289799998840851179321128741167487011949401064997365320061835185) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387000916551289799998840851179321128741167487011949401064997365320061835185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (77941347303843282118725252256056782422175447974196708040915863595741410912 : Int) * (77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757 : Int) = (151693967391833839887064916575523007268857022560469980677040587302956485025433115218614126401760 : Int) * 1001729402724599441164561 * 387000916551289799998840851179321128741167487011949401064997365320061835185 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH2) = N3.frac (151693967391833839887064916575523007268857022560469980677040587302956485025433115218614126401760) (77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757 + (151693967391833839887064916575523007268857022560469980677040587302956485025433115218614126401760 : Int) * 3) * (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 : Int) = (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037 : Int) * 3 * 77534039398159216308955188256358206249992849900516419885221306611159276345787846532983965448975757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH2)) = N3.frac (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037) (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037 : Int) * 232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 = (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037 : Int) * 232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH2)) = q11EdgeS000G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 1 4 q11EdgeS000G033082P07LogH2 q11EdgeS000G033082P07LogH1 q11EdgeS000G033082P07LogH2_exact hBridge32
theorem q11EdgeS000G033082P07LogH0_exact : hsum (q11EdgeS000G033082P07LogY ^ 2) 0 6 = q11EdgeS000G033082P07LogH0 := by
  have hBridge1 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt2 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge6 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge8 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P07LogH0 = N3.frac (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652) (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P07LogH1 = N3.frac (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037) (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271) := rfl
  have hInt19 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9731289786438797003025 : Int) * (77989121300334717828616383006084775271799420968197829827252428373068145800864145878639807828181037 : Int) * (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) = (252978246521094556893982257190644217966017539612294662648361084078013987918054610587978161052701507118485285057578878975 : Int) * 1001729402724599441164561 * 232602118194477648926865564769074618749978549701549259655663919833477829037363539598951896346927271 := rfl
  have hBridge23 : ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH1) = N3.frac (252978246521094556893982257190644217966017539612294662648361084078013987918054610587978161052701507118485285057578878975) (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 + (252978246521094556893982257190644217966017539612294662648361084078013987918054610587978161052701507118485285057578878975 : Int) * 1) * (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) = (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652 : Int) * 1 * 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH1)) = N3.frac (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652) (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652 : Int) * 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 = (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652 : Int) * 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P07LogY ^ 2) * q11EdgeS000G033082P07LogH1)) = q11EdgeS000G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 0 5 q11EdgeS000G033082P07LogH1 q11EdgeS000G033082P07LogH0 q11EdgeS000G033082P07LogH1_exact hBridge32
theorem q11EdgeS000G033082P07LogP0_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P07LogP0 := by
  have hBridge1 : q11EdgeS000G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P07LogP1_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P07LogP1 := by
  have hBridge1 : q11EdgeS000G033082P07LogP1 = N3.frac (9731289786438797003025) (1001729402724599441164561) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9731289786438797003025 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP0 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9731289786438797003025 : Int) * 1001729402724599441164561 = (9731289786438797003025 : Int) * 1001729402724599441164561 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP0 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 0 q11EdgeS000G033082P07LogP0 q11EdgeS000G033082P07LogP1 q11EdgeS000G033082P07LogP0_exact hBridge19
theorem q11EdgeS000G033082P07LogP2_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P07LogP2 := by
  have hBridge1 : q11EdgeS000G033082P07LogP2 = N3.frac (94698000907648047383521730015163721859150625) (1003461796282982734299664098381038098247882322721) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP1 = N3.frac (9731289786438797003025) (1001729402724599441164561) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003461796282982734299664098381038098247882322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9731289786438797003025 : Int) * (9731289786438797003025 : Int) * (1003461796282982734299664098381038098247882322721 : Int) = (94698000907648047383521730015163721859150625 : Int) * 1001729402724599441164561 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP1 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (94698000907648047383521730015163721859150625) (1003461796282982734299664098381038098247882322721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003461796282982734299664098381038098247882322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003461796282982734299664098381038098247882322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94698000907648047383521730015163721859150625 : Int) * 1003461796282982734299664098381038098247882322721 = (94698000907648047383521730015163721859150625 : Int) * 1003461796282982734299664098381038098247882322721 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP1 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 1 q11EdgeS000G033082P07LogP1 q11EdgeS000G033082P07LogP2 q11EdgeS000G033082P07LogP1_exact hBridge19
theorem q11EdgeS000G033082P07LogP3_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P07LogP3 := by
  have hBridge1 : q11EdgeS000G033082P07LogP3 = N3.frac (921533689028767371776843728998994879546314436654516225422055640625) (1005197185847505974022963249816418516210824641589478963805187961870290481) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP2 = N3.frac (94698000907648047383521730015163721859150625) (1003461796282982734299664098381038098247882322721) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1003461796282982734299664098381038098247882322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005197185847505974022963249816418516210824641589478963805187961870290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94698000907648047383521730015163721859150625 : Int) * (9731289786438797003025 : Int) * (1005197185847505974022963249816418516210824641589478963805187961870290481 : Int) = (921533689028767371776843728998994879546314436654516225422055640625 : Int) * 1003461796282982734299664098381038098247882322721 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP2 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (921533689028767371776843728998994879546314436654516225422055640625) (1005197185847505974022963249816418516210824641589478963805187961870290481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005197185847505974022963249816418516210824641589478963805187961870290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005197185847505974022963249816418516210824641589478963805187961870290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (921533689028767371776843728998994879546314436654516225422055640625 : Int) * 1005197185847505974022963249816418516210824641589478963805187961870290481 = (921533689028767371776843728998994879546314436654516225422055640625 : Int) * 1005197185847505974022963249816418516210824641589478963805187961870290481 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP2 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 2 q11EdgeS000G033082P07LogP2 q11EdgeS000G033082P07LogP3 q11EdgeS000G033082P07LogP2_exact hBridge19
theorem q11EdgeS000G033082P07LogP4_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P07LogP4 := by
  have hBridge1 : q11EdgeS000G033082P07LogP4 = N3.frac (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625) (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP3 = N3.frac (921533689028767371776843728998994879546314436654516225422055640625) (1005197185847505974022963249816418516210824641589478963805187961870290481) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1005197185847505974022963249816418516210824641589478963805187961870290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921533689028767371776843728998994879546314436654516225422055640625 : Int) * (9731289786438797003025 : Int) * (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 : Int) = (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625 : Int) * 1005197185847505974022963249816418516210824641589478963805187961870290481 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP3 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625) (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625 : Int) * 1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 = (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625 : Int) * 1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP3 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 3 q11EdgeS000G033082P07LogP3 q11EdgeS000G033082P07LogP4 q11EdgeS000G033082P07LogP3_exact hBridge19
theorem q11EdgeS000G033082P07LogP5_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P07LogP5 := by
  have hBridge1 : q11EdgeS000G033082P07LogP5 = N3.frac (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625) (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP4 = N3.frac (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625) (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8967711375904910406074459497071655872973874227742681401709216521784182487091046437890625 : Int) * (9731289786438797003025 : Int) * (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 : Int) = (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625 : Int) * 1006935576599470341674742704628028652597309738967745712795081904041029562932309695233557992843841 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP4 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625) (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625 : Int) * 1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 = (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625 : Int) * 1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP4 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 4 q11EdgeS000G033082P07LogP4 q11EdgeS000G033082P07LogP5 q11EdgeS000G033082P07LogP4_exact hBridge19
theorem q11EdgeS000G033082P07LogP6_exact : (q11EdgeS000G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P07LogP6 := by
  have hBridge1 : q11EdgeS000G033082P07LogP6 = N3.frac (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625) (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361) := rfl
  have hBridge2 : q11EdgeS000G033082P07LogP5 = N3.frac (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625) (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801) := rfl
  have hBridge3 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hInt4 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge8 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge10 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge9.trans hBridge8
  have hInt11 : (1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87267398120074466017617773942890710289089367078016069465961836590448271855268890954281964374913758052744140625 : Int) * (9731289786438797003025 : Int) * (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 : Int) = (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625 : Int) * 1008676973729137574975266903905280781093803840445222868226231492751776025001121093061236090414601426126140725753256318801 * 1001729402724599441164561 := rfl
  have hBridge15 : (q11EdgeS000G033082P07LogP5 * (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625) (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625 : Int) * 1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 = (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625 : Int) * 1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 := rfl
  have hBridge19 : (q11EdgeS000G033082P07LogP5 * (q11EdgeS000G033082P07LogY ^ 2)) = q11EdgeS000G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07LogY ^ 2) 5 q11EdgeS000G033082P07LogP5 q11EdgeS000G033082P07LogP6 q11EdgeS000G033082P07LogP5_exact hBridge19
def q11EdgeS000G033082P07LogPositive : QI := ⟨((544677052737 : Rat) / 1099511627776), ((136169263185 : Rat) / 274877906944)⟩
theorem q11EdgeS000G033082P07LogPositive_exact : logPos q11EdgeS000G033082P07LogArgument q11EdgeS000G033082P07LogK = q11EdgeS000G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P07LogArgument q11EdgeS000G033082P07LogK q11EdgeS000G033082P07LogDown q11EdgeS000G033082P07LogUp q11EdgeS000G033082P07LogY q11EdgeS000G033082P07LogH0 q11EdgeS000G033082P07LogP6 q11EdgeS000G033082P07LogPositive
    q11EdgeS000G033082P07LogDown_exact q11EdgeS000G033082P07LogUp_exact q11EdgeS000G033082P07LogY_exact q11EdgeS000G033082P07LogH0_exact q11EdgeS000G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07LogDown = N3.frac (451108513943) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P07LogUp = N3.frac (902217027887) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P07LogY = N3.frac (-98647299945) (1000864327831) := rfl
  have hBridge7 : q11EdgeS000G033082P07LogH0 = N3.frac (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652) (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677) := rfl
  have hBridge8 : q11EdgeS000G033082P07LogP6 = N3.frac (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625) (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451108513943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451108513942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000864327831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000864327830 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98647299945 : Int) * 1 < (0 : Int) * 1000864327831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98647299944 rfl
  have hBridge16 : q11EdgeS000G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P07LogY) = N3.frac (98647299945) (1000864327831) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98647299945) (1000864327831))
  have hInt18 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98647299945 : Int) * (77921105223664687829989533857897264362188913253894455516068186025964767913004378776303157122977011318831321168058315426652 : Int) * (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) = (-7686706639044756772469768712690724444531808842510512292666038113975404018316454619244369598960776486908413366126076395144360491134140 : Int) * 1000864327831 * 77668126977143593273095551600706620144222895714282160853419824941886753925086324165715178961924309811712835883000736547677 := rfl
  have hBridge22 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0) = N3.frac (-7686706639044756772469768712690724444531808842510512292666038113975404018316454619244369598960776486908413366126076395144360491134140) (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7686706639044756772469768712690724444531808842510512292666038113975404018316454619244369598960776486908413366126076395144360491134140 : Int) * (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) = (-15373413278089513544939537425381448889063617685021024585332076227950808036632909238488739197921552973816826732252152790288720982268280 : Int) * 1 * 77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) = N3.frac (-15373413278089513544939537425381448889063617685021024585332076227950808036632909238488739197921552973816826732252152790288720982268280) (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011294717757622173809541479297134117530232342818750780921504678685104931854949999288076899676380754943189728534405591348301311477430499983745171756283687991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98647299945 : Int) * (849224340014968925473526134400867202406612846267468387568208447722884599211442914858334318791868586628066279461794245033379150390625 : Int) * (1011294717757622173809541479297134117530232342818750780921504678685104931854949999288076899676380754943189728534405591348301311477430499983745171756283687991 : Int) = (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 1000864327831 * 1010421382435745464435397944152442977358261094896667059512826809172454253565019422033557761087526756740381849660177042438134763505604003319211361 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) = N3.frac (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625) (1011294717757622173809541479297134117530232342818750780921504678685104931854949999288076899676380754943189728534405591348301311477430499983745171756283687991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000864327831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98647299945 : Int) * (-98647299945 : Int) * (1001729402724599441164561 : Int) = (9731289786438797003025 : Int) * 1000864327831 * 1000864327831 := rfl
  have hBridge37 : (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) = N3.frac (9731289786438797003025) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P07LogY ^ 2) = (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogY) := pow_two q11EdgeS000G033082P07LogY
  have hBridge39 : (q11EdgeS000G033082P07LogY ^ 2) = N3.frac (9731289786438797003025) (1001729402724599441164561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001729402724599441164561 - (9731289786438797003025 : Int) * 1) * (1001729402724599441164561 : Int) = (991998112938160644161536 : Int) * 1 * 1001729402724599441164561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2)) = N3.frac (991998112938160644161536) (1001729402724599441164561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1011294717757622173809541479297134117530232342818750780921504678685104931854949999288076899676380754943189728534405591348301311477430499983745171756283687991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001729402724599441164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1001470505818522440672215546290747522850628027598776975386873304124601017870510906001953473465679418801632941967796991898434861177751319425414733079003529216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991998112938160644161536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 1001729402724599441164561 * (1001470505818522440672215546290747522850628027598776975386873304124601017870510906001953473465679418801632941967796991898434861177751319425414733079003529216 : Int) = (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 1011294717757622173809541479297134117530232342818750780921504678685104931854949999288076899676380754943189728534405591348301311477430499983745171756283687991 * (991998112938160644161536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))) = N3.frac (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625) (1001470505818522440672215546290747522850628027598776975386873304124601017870510906001953473465679418801632941967796991898434861177751319425414733079003529216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1001470505818522440672215546290747522850628027598776975386873304124601017870510906001953473465679418801632941967796991898434861177751319425414733079003529216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * (500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 : Int) = (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 1 * 1001470505818522440672215546290747522850628027598776975386873304124601017870510906001953473465679418801632941967796991898434861177751319425414733079003529216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2)))) = N3.frac (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625) (500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902217027887 : Int) * 549755813888 - (451108513943 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902217027886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451108513943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902217027886 : Int) = (1 : Int) * 1099511627776 * (451108513943 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) / q11EdgeS000G033082P07LogDown) = N3.frac (1) (902217027886) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15373413278089513544939537425381448889063617685021024585332076227950808036632909238488739197921552973816826732252152790288720982268280 : Int) * 500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 - (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587) * (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) = (-7625198480648080427746842492708542783762212654390408159097835576859673493978385740783202722305894017386590114056308580546013053599274765268363469200412642165 : Int) * 77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 * 500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) = N3.frac (-7625198480648080427746842492708542783762212654390408159097835576859673493978385740783202722305894017386590114056308580546013053599274765268363469200412642165) (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7625198480648080427746842492708542783762212654390408159097835576859673493978385740783202722305894017386590114056308580546013053599274765268363469200412642165 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) * (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Int) = (9107689921355671035025099018945809613482213874204541797071079364473292398573497089353706379036705107625628256068565091875637927161676576332029870896215586041573345845314311 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogK : Rat) * L2.lo)) = N3.frac (9107689921355671035025099018945809613482213874204541797071079364473292398573497089353706379036705107625628256068565091875637927161676576332029870896215586041573345845314311) (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15373413278089513544939537425381448889063617685021024585332076227950808036632909238488739197921552973816826732252152790288720982268280 : Int) * 500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 + (83773688190051305381041283737038729783918163297237127724246567888802249299032319698275202728948710492122070425407810057682579585493248291015625 : Int) * 77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587) * (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) = (-7625198480635179279765574591679862426066708690003684761950061059190139522523510194391151745072359636166332012640521781700500250850391648012197508963596235915 : Int) * 77735257700871580381644832469477407475279492796915425549232254408111174604154024764769094447120246681998565656834349544068656089498587 * 500735252909261220336107773145373761425314013799388487693436652062300508935255453000976736732839709400816470983898495949217430588875659712707366539501764608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) = N3.frac (-7625198480635179279765574591679862426066708690003684761950061059190139522523510194391151745072359636166332012640521781700500250850391648012197508963596235915) (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902217027886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7625198480635179279765574591679862426066708690003684761950061059190139522523510194391151745072359636166332012640521781700500250850391648012197508963596235915 : Int) * 902217027886 + (1 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) * (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) = (-7625198480592443869900438516360182457536301728939084269147216985921419475087837959887857372962093094900166680048056328719378677707197102260764845897585259659 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 * 902217027886 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) / q11EdgeS000G033082P07LogDown)) = N3.frac (-7625198480592443869900438516360182457536301728939084269147216985921419475087837959887857372962093094900166680048056328719378677707197102260764845897585259659) (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7625198480592443869900438516360182457536301728939084269147216985921419475087837959887857372962093094900166680048056328719378677707197102260764845897585259659 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816) * (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Int) = (9107689921382200613179167293835933667528745181417141393848217011148787037227701650160048736925792590253257842639629520896756684484864331533220993646579321385448499970309369 : Int) * 38556614474013113965880298532193779629749179062552913552394622208797139188014669881075208728428657623862868265760184188089742155343425797878467223541635874816 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) / q11EdgeS000G033082P07LogDown)) + ((q11EdgeS000G033082P07LogK : Rat) * L2.hi)) = N3.frac (9107689921382200613179167293835933667528745181417141393848217011148787037227701650160048736925792590253257842639629520896756684484864331533220993646579321385448499970309369) (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544677052737 : Int) * 18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 ≤ (9107689921355671035025099018945809613482213874204541797071079364473292398573497089353706379036705107625628256068565091875637927161676576332029870896215586041573345845314311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10382518710187278369132268880156516783411687127111801225669103583569708884608724111253075152510816073477223336244608868803085219019201514110007105949597898476144789957902336 rfl
  have hInt115 : (9107689921355671035025099018945809613482213874204541797071079364473292398573497089353706379036705107625628256068565091875637927161676576332029870896215586041573345845314311 : Int) * 1099511627776 < ((544677052737 : Int)+1) * 18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002707765534612064122115414445772239868065157201836294355492730286959200496537634712505181403300606602650829176011185484702292493281032638376999514210101523855210042097663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogK : Rat) * L2.lo))) = N3.frac (544677052737) 1099511627776 := root129_rdn_cert (544677052737 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544677052740 : Int)-1) * 18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 < (9107689921382200613179167293835933667528745181417141393848217011148787037227701650160048736925792590253257842639629520896756684484864331533220993646579321385448499970309369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2781645419133715743704026502225775976722694507436383583802975952501759353062857646690447775853711116446435659385667905251999426527298169946695639045815722172341979493433343 rfl
  have hInt119 : (9107689921382200613179167293835933667528745181417141393848217011148787037227701650160048736925792590253257842639629520896756684484864331533220993646579321385448499970309369 : Int) * 1099511627776 ≤ (544677052740 : Int) * 18385226475721890433254384294602289023279752284313637520024596313856668085105261745965580333914116680079874165420620054287787511512482546748384105463808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15603581056588174689550357792376513046557057776877253936221620361354908732042404099275132558060405563633438506034952149035788084985184376801688466417992277827658020506566656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) / q11EdgeS000G033082P07LogDown)) + ((q11EdgeS000G033082P07LogK : Rat) * L2.hi))) = N3.frac (544677052740) 1099511627776 := root129_rup_cert (544677052740 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P07LogPositive.lo = N3.frac (544677052737) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G033082P07LogPositive.hi = N3.frac (136169263185) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544677052737 : Int) * 1099511627776 = (544677052737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogK : Rat) * L2.lo))) = q11EdgeS000G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544677052740 : Int) * 274877906944 = (136169263185 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P07LogY * q11EdgeS000G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P07LogY) * q11EdgeS000G033082P07LogP6) / ((1 : Rat) - (q11EdgeS000G033082P07LogY ^ 2))))) + ((q11EdgeS000G033082P07LogUp - q11EdgeS000G033082P07LogDown) / q11EdgeS000G033082P07LogDown)) + ((q11EdgeS000G033082P07LogK : Rat) * L2.hi))) = q11EdgeS000G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P07LogValue : QI := ⟨((544677052737 : Rat) / 1099511627776), ((136169263185 : Rat) / 274877906944)⟩
theorem q11EdgeS000G033082P07LogValue_exact : logI q11EdgeS000G033082P07LogArgument = q11EdgeS000G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P07LogArgument q11EdgeS000G033082P07LogK q11EdgeS000G033082P07LogPositive q11EdgeS000G033082P07LogValue q11EdgeS000G033082P07LogK_exact q11EdgeS000G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07LogArgument = N3.frac (40119428522390103699298353725508926424089) (24446323221948832799079697342054031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24446323221948832799079697342054031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24446323221948832799079697342054031640624 rfl
  have hInt7 : (0 : Int) * 24446323221948832799079697342054031640625 < (40119428522390103699298353725508926424089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40119428522390103699298353725508926424088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P07LogPositive.lo = N3.frac (544677052737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G033082P07LogPositive.hi = N3.frac (136169263185) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G033082P07LogValue.lo = N3.frac (544677052737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G033082P07LogValue.hi = N3.frac (136169263185) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544677052737 : Int) * 1099511627776 = (544677052737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G033082P07LogPositive.lo = q11EdgeS000G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136169263185 : Int) * 274877906944 = (136169263185 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G033082P07LogPositive.hi = q11EdgeS000G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P07AtanMagnitude : Rat := ((200087149067575209467 : Rat) / 9195721853125000000)
def q11EdgeS000G033082P07AtanReduced : Rat := ((9195721853125000000 : Rat) / 200087149067575209467)
def q11EdgeS000G033082P07AtanRatio : Rat := ((9195721853125000000 : Rat) / 200087149067575209467)
def q11EdgeS000G033082P07AtanDown : Rat := ((25265998217 : Rat) / 549755813888)
def q11EdgeS000G033082P07AtanUp : Rat := ((50531996435 : Rat) / 1099511627776)
def q11EdgeS000G033082P07AtanIndex : Nat := 0
theorem q11EdgeS000G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P07AtanArgument = q11EdgeS000G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P07AtanArgument = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9195721853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9195721853124999999 rfl
  have hInt5 : (0 : Int) * 9195721853125000000 ≤ (200087149067575209467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200087149067575209467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P07AtanMagnitude = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hInt8 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200087149067575209467 : Int) * 9195721853125000000 = (200087149067575209467 : Int) * 9195721853125000000 := rfl
  have hBridge11 : q11EdgeS000G033082P07AtanArgument = q11EdgeS000G033082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P07AtanMagnitude = q11EdgeS000G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P07AtanMagnitude = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9195721853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9195721853124999999 rfl
  have hInt5 : (1 : Int) * 9195721853125000000 < (200087149067575209467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190891427214450209466 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9195721853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9195721853125000000 * (200087149067575209467 : Int) = (9195721853125000000 : Int) * 1 * (200087149067575209467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P07AtanMagnitude) = N3.frac (9195721853125000000) (200087149067575209467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P07AtanReduced = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hInt14 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9195721853125000000 : Int) * 200087149067575209467 = (9195721853125000000 : Int) * 200087149067575209467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P07AtanMagnitude) = q11EdgeS000G033082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P07AtanIndex_exact : atIdx q11EdgeS000G033082P07AtanReduced = q11EdgeS000G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P07AtanReduced = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200087149067575209467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200087149067575209466 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9195721853125000000 : Int) * 8 < (1 : Int) * 200087149067575209467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126521374242575209466 rfl
  have hBridge13 : q11EdgeS000G033082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P07AtanIndex]
theorem q11EdgeS000G033082P07AtanRatio_exact : (q11EdgeS000G033082P07AtanReduced - (q11EdgeS000G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P07AtanReduced * ((q11EdgeS000G033082P07AtanIndex : Rat) / 4)) = q11EdgeS000G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P07AtanReduced = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9195721853125000000 : Int) * 1 - (0 : Int) * 200087149067575209467) * (200087149067575209467 : Int) = (9195721853125000000 : Int) * 200087149067575209467 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P07AtanReduced - ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9195721853125000000) (200087149067575209467) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9195721853125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200087149067575209467 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P07AtanReduced * ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P07AtanReduced * ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9195721853125000000 : Int) * 1 * (200087149067575209467 : Int) = (9195721853125000000 : Int) * 200087149067575209467 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P07AtanReduced - ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P07AtanReduced * ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9195721853125000000) (200087149067575209467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P07AtanRatio = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hInt35 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200087149067575209467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9195721853125000000 : Int) * 200087149067575209467 = (9195721853125000000 : Int) * 200087149067575209467 := rfl
  have hBridge38 : ((q11EdgeS000G033082P07AtanReduced - ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P07AtanReduced * ((q11EdgeS000G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P07AtanDown_exact : rdn q11EdgeS000G033082P07AtanRatio = q11EdgeS000G033082P07AtanDown := by
  have hBridge1 : q11EdgeS000G033082P07AtanRatio = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hInt2 : 0 < (200087149067575209467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50531996434 : Int) * 200087149067575209467 ≤ (9195721853125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132867032586752959322 rfl
  have hInt4 : (9195721853125000000 : Int) * 1099511627776 < ((50531996434 : Int)+1) * 200087149067575209467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67220116480822250144 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P07AtanRatio) = N3.frac (50531996434) 1099511627776 := root129_rdn_cert (50531996434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50531996434 : Int) * 549755813888 = (25265998217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P07AtanRatio) = q11EdgeS000G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P07AtanUp_exact : rup q11EdgeS000G033082P07AtanRatio = q11EdgeS000G033082P07AtanUp := by
  have hBridge1 : q11EdgeS000G033082P07AtanRatio = N3.frac (9195721853125000000) (200087149067575209467) := rfl
  have hInt2 : 0 < (200087149067575209467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50531996435 : Int)-1) * 200087149067575209467 < (9195721853125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132867032586752959321 rfl
  have hInt4 : (9195721853125000000 : Int) * 1099511627776 ≤ (50531996435 : Int) * 200087149067575209467 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67220116480822250145 rfl
  have hBridge5 : (rup q11EdgeS000G033082P07AtanRatio) = N3.frac (50531996435) 1099511627776 := root129_rup_cert (50531996435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P07AtanUp = N3.frac (50531996435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50531996435 : Int) * 1099511627776 = (50531996435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P07AtanRatio) = q11EdgeS000G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P07AtanH0 : Rat := ((8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G033082P07AtanH1 : Rat := ((9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G033082P07AtanH2 : Rat := ((19102824147944325851836536915695269508385014495348446954966705428262962037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G033082P07AtanH3 : Rat := ((9028211006038220824116111287339752399373024106655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G033082P07AtanH4 : Rat := ((3318800667947117205830183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P07AtanP1 : Rat := ((638370665901447179089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082P07AtanP2 : Rat := ((407517107083457096167445065057515638869921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082P07AtanP3 : Rat := ((260146967015097863590273196969837268725762873465256925262281969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082P07AtanP4 : Rat := ((166070192565669837784521087888033297285554416678546301600320945494345167405958546241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082P07AtanP5 : Rat := ((106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082P07AtanP6 : Rat := ((67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082P07AtanH6_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 6 0 = q11EdgeS000G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P07AtanH5_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 5 1 = q11EdgeS000G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-638370665901447179089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH6)) = q11EdgeS000G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 5 0 q11EdgeS000G033082P07AtanH6 q11EdgeS000G033082P07AtanH5 q11EdgeS000G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f58201fc1966aac5 : q11EdgeS000G033082P07AtanH4 = N3.frac (3318800667947117205830183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanH4_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 4 2 = q11EdgeS000G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH4 = N3.frac (3318800667947117205830183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f58201fc1966aac5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-638370665901447179089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-638370665901447179089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH5) = N3.frac (-638370665901447179089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-638370665901447179089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318800667947117205830183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH5)) = N3.frac (3318800667947117205830183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318800667947117205830183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318800667947117205830183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH5)) = q11EdgeS000G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 4 1 q11EdgeS000G033082P07AtanH5 q11EdgeS000G033082P07AtanH4 q11EdgeS000G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91f8352b8814b9e1 : q11EdgeS000G033082P07AtanH3 = N3.frac (9028211006038220824116111287339752399373024106655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanH3_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 3 3 = q11EdgeS000G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH3 = N3.frac (9028211006038220824116111287339752399373024106655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91f8352b8814b9e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH4 = N3.frac (3318800667947117205830183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f58201fc1966aac5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-638370665901447179089 : Int) * (3318800667947117205830183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2118624992391568895598373584606969249722643287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH4) = N3.frac (-2118624992391568895598373584606969249722643287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2118624992391568895598373584606969249722643287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028211006038220824116111287339752399373024106655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH4)) = N3.frac (9028211006038220824116111287339752399373024106655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028211006038220824116111287339752399373024106655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028211006038220824116111287339752399373024106655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH4)) = q11EdgeS000G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 3 2 q11EdgeS000G033082P07AtanH4 q11EdgeS000G033082P07AtanH3 q11EdgeS000G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f3f41e81bf0660a : q11EdgeS000G033082P07AtanH2 = N3.frac (19102824147944325851836536915695269508385014495348446954966705428262962037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanH2_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 2 4 = q11EdgeS000G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH2 = N3.frac (19102824147944325851836536915695269508385014495348446954966705428262962037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f3f41e81bf0660a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH3 = N3.frac (9028211006038220824116111287339752399373024106655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91f8352b8814b9e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-638370665901447179089 : Int) * (9028211006038220824116111287339752399373024106655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5763345071823393386521266907329009161891915101572915188762344021737295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH3) = N3.frac (-5763345071823393386521266907329009161891915101572915188762344021737295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5763345071823393386521266907329009161891915101572915188762344021737295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102824147944325851836536915695269508385014495348446954966705428262962037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH3)) = N3.frac (19102824147944325851836536915695269508385014495348446954966705428262962037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102824147944325851836536915695269508385014495348446954966705428262962037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102824147944325851836536915695269508385014495348446954966705428262962037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH3)) = q11EdgeS000G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 2 3 q11EdgeS000G033082P07AtanH3 q11EdgeS000G033082P07AtanH2 q11EdgeS000G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5200ecdbe10c0974 : q11EdgeS000G033082P07AtanH1 = N3.frac (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanH1_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 1 5 = q11EdgeS000G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH1 = N3.frac (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5200ecdbe10c0974
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH2 = N3.frac (19102824147944325851836536915695269508385014495348446954966705428262962037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f3f41e81bf0660a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-638370665901447179089 : Int) * (19102824147944325851836536915695269508385014495348446954966705428262962037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12194682571921464617811224079531301306018278086905494638311553216771225296653115386553147244293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH2) = N3.frac (-12194682571921464617811224079531301306018278086905494638311553216771225296653115386553147244293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12194682571921464617811224079531301306018278086905494638311553216771225296653115386553147244293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH2)) = N3.frac (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH2)) = q11EdgeS000G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 1 4 q11EdgeS000G033082P07AtanH2 q11EdgeS000G033082P07AtanH1 q11EdgeS000G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94cf01475bde9a85 : q11EdgeS000G033082P07AtanH0 = N3.frac (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanH0_exact : hsum (-q11EdgeS000G033082P07AtanDown ^ 2) 0 6 = q11EdgeS000G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge8 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (-638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P07AtanH0 = N3.frac (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94cf01475bde9a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P07AtanH1 = N3.frac (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5200ecdbe10c0974
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-638370665901447179089 : Int) * (9624778077149372071187853114302627653249152516139398994771192575824884178127721241162357830926587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6144175990263495000420568196559660909542238079896103949946205496000728044817093443278822247894116247511135654200539243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH1) = N3.frac (-6144175990263495000420568196559660909542238079896103949946205496000728044817093443278822247894116247511135654200539243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6144175990263495000420568196559660909542238079896103949946205496000728044817093443278822247894116247511135654200539243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH1)) = N3.frac (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P07AtanDown ^ 2)) * q11EdgeS000G033082P07AtanH1)) = q11EdgeS000G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P07AtanDown ^ 2) 0 5 q11EdgeS000G033082P07AtanH1 q11EdgeS000G033082P07AtanH0 q11EdgeS000G033082P07AtanH1_exact hBridge33
theorem q11EdgeS000G033082P07AtanP0_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d3221003ff1b31d : q11EdgeS000G033082P07AtanP1 = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP1_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP1 = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d3221003ff1b31d
  have hBridge2 : q11EdgeS000G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP0 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (638370665901447179089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (638370665901447179089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP0 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 0 q11EdgeS000G033082P07AtanP0 q11EdgeS000G033082P07AtanP1 q11EdgeS000G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac2303826552a092 : q11EdgeS000G033082P07AtanP2 = N3.frac (407517107083457096167445065057515638869921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP2_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP2 = N3.frac (407517107083457096167445065057515638869921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac2303826552a092
  have hBridge2 : q11EdgeS000G033082P07AtanP1 = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d3221003ff1b31d
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (638370665901447179089 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (407517107083457096167445065057515638869921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP1 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (407517107083457096167445065057515638869921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407517107083457096167445065057515638869921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (407517107083457096167445065057515638869921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP1 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 1 q11EdgeS000G033082P07AtanP1 q11EdgeS000G033082P07AtanP2 q11EdgeS000G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a105698116507a78 : q11EdgeS000G033082P07AtanP3 = N3.frac (260146967015097863590273196969837268725762873465256925262281969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP3_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP3 = N3.frac (260146967015097863590273196969837268725762873465256925262281969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a105698116507a78
  have hBridge2 : q11EdgeS000G033082P07AtanP2 = N3.frac (407517107083457096167445065057515638869921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac2303826552a092
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407517107083457096167445065057515638869921 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (260146967015097863590273196969837268725762873465256925262281969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP2 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (260146967015097863590273196969837268725762873465256925262281969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260146967015097863590273196969837268725762873465256925262281969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (260146967015097863590273196969837268725762873465256925262281969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP2 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 2 q11EdgeS000G033082P07AtanP2 q11EdgeS000G033082P07AtanP3 q11EdgeS000G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca4f2e3f0f588b6b : q11EdgeS000G033082P07AtanP4 = N3.frac (166070192565669837784521087888033297285554416678546301600320945494345167405958546241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP4_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP4 = N3.frac (166070192565669837784521087888033297285554416678546301600320945494345167405958546241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca4f2e3f0f588b6b
  have hBridge2 : q11EdgeS000G033082P07AtanP3 = N3.frac (260146967015097863590273196969837268725762873465256925262281969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a105698116507a78
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260146967015097863590273196969837268725762873465256925262281969 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (166070192565669837784521087888033297285554416678546301600320945494345167405958546241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP3 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (166070192565669837784521087888033297285554416678546301600320945494345167405958546241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166070192565669837784521087888033297285554416678546301600320945494345167405958546241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (166070192565669837784521087888033297285554416678546301600320945494345167405958546241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP3 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 3 q11EdgeS000G033082P07AtanP3 q11EdgeS000G033082P07AtanP4 q11EdgeS000G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_05fb5c72a90510f6 : q11EdgeS000G033082P07AtanP5 = N3.frac (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP5_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP5 = N3.frac (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05fb5c72a90510f6
  have hBridge2 : q11EdgeS000G033082P07AtanP4 = N3.frac (166070192565669837784521087888033297285554416678546301600320945494345167405958546241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ca4f2e3f0f588b6b
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166070192565669837784521087888033297285554416678546301600320945494345167405958546241 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP4 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP4 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 4 q11EdgeS000G033082P07AtanP4 q11EdgeS000G033082P07AtanP5 q11EdgeS000G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efc657692d09c963 : q11EdgeS000G033082P07AtanP6 = N3.frac (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanP6_exact : (q11EdgeS000G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P07AtanP6 = N3.frac (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efc657692d09c963
  have hBridge2 : q11EdgeS000G033082P07AtanP5 = N3.frac (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05fb5c72a90510f6
  have hBridge3 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25265998217 : Int) * (25265998217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (638370665901447179089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P07AtanDown ^ 2) = (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanDown) := pow_two q11EdgeS000G033082P07AtanDown
  have hBridge10 : (q11EdgeS000G033082P07AtanDown ^ 2) = N3.frac (638370665901447179089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106014339414528217136036948236196021635823128386937043610167902671537000909396857885681219464020814754449 : Int) * (638370665901447179089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P07AtanP5 * (q11EdgeS000G033082P07AtanDown ^ 2)) = N3.frac (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P07AtanP5 * (q11EdgeS000G033082P07AtanDown ^ 2)) = q11EdgeS000G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P07AtanDown ^ 2) 5 q11EdgeS000G033082P07AtanP5 q11EdgeS000G033082P07AtanP6 q11EdgeS000G033082P07AtanP5_exact hBridge19
def q11EdgeS000G033082P07AtanSeries : QI := ⟨((866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Rat) / (45045 * 2 ^ 507)), ((866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G033082P07AtanShifted : QI := ⟨((866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Rat) / (45045 * 2 ^ 507)), ((866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G033082P07AtanPositive : QI := ⟨((548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G033082P07AtanValue : QI := ⟨((209576545309 : Rat) / 137438953472), ((838306181237 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9eefca4c51f91d3b : q11EdgeS000G033082P07AtanSeries.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6b7c880622b2846 : q11EdgeS000G033082P07AtanSeries.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanSeries_exact : atser q11EdgeS000G033082P07AtanRatio = q11EdgeS000G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P07AtanRatio q11EdgeS000G033082P07AtanDown q11EdgeS000G033082P07AtanUp q11EdgeS000G033082P07AtanH0 q11EdgeS000G033082P07AtanP6 q11EdgeS000G033082P07AtanSeries
    q11EdgeS000G033082P07AtanDown_exact q11EdgeS000G033082P07AtanUp_exact q11EdgeS000G033082P07AtanH0_exact q11EdgeS000G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07AtanDown = N3.frac (25265998217) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P07AtanUp = N3.frac (50531996435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P07AtanH0 = N3.frac (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94cf01475bde9a85
  have hBridge7 : q11EdgeS000G033082P07AtanP6 = N3.frac (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efc657692d09c963
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25265998217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25265998217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25265998217 : Int) * (8731644718122176215114579364411288136504940742538521349134267339829530532002404331743948862435384776257766687476238976917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (220613719879552371839244770671920599311607085412668936461042833101734251505519809285555688458831610034637677058176650220650826156989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) = N3.frac (220613719879552371839244770671920599311607085412668936461042833101734251505519809285555688458831610034637677058176650220650826156989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25265998217 : Int) * (67676444447154415842606551271184008954410016078406548195504361629507580303545813319055839260705471219586503828562481262516961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) = N3.frac (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat)) = N3.frac (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((220613719879552371839244770671920599311607085412668936461042833101734251505519809285555688458831610034637677058176650220650826156989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) - ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat))) = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((220613719879552371839244770671920599311607085412668936461042833101734251505519809285555688458831610034637677058176650220650826156989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1709912924734703021402973677050254253721035500523961178908737768346861738537372838097079686884423033996217421209723325251849445558258537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (866793271901765204361984222704922651578029563678050422993651016048587203791499087527072221279839787079164407233216242853533086640182697345273777789668388913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) + ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat))) = N3.frac (866793271901765204361984222704922651578029563678050422993651016048587203791499087527072221279839787079164407233216242853533086640182697345273777789668388913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50531996435 : Int) * 549755813888 - (25265998217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082P07AtanUp - q11EdgeS000G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((866793271901765204361984222704922651578029563678050422993651016048587203791499087527072221279839787079164407233216242853533086640182697345273777789668388913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) + ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P07AtanUp - q11EdgeS000G033082P07AtanDown)) = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P07AtanSeries.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9eefca4c51f91d3b
  have hBridge52 : q11EdgeS000G033082P07AtanSeries.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6b7c880622b2846
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) - ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat))) = q11EdgeS000G033082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanH0) + ((q11EdgeS000G033082P07AtanDown * q11EdgeS000G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P07AtanUp - q11EdgeS000G033082P07AtanDown)) = q11EdgeS000G033082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e775c40898cc7804 : q11EdgeS000G033082P07AtanShifted.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a94b33920511e403 : q11EdgeS000G033082P07AtanShifted.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanShifted_exact : atanS q11EdgeS000G033082P07AtanReduced = q11EdgeS000G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P07AtanReduced q11EdgeS000G033082P07AtanRatio q11EdgeS000G033082P07AtanIndex q11EdgeS000G033082P07AtanSeries q11EdgeS000G033082P07AtanShifted
    q11EdgeS000G033082P07AtanIndex_exact q11EdgeS000G033082P07AtanRatio_exact q11EdgeS000G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07AtanSeries.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9eefca4c51f91d3b
  have hBridge5 : q11EdgeS000G033082P07AtanSeries.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6b7c880622b2846
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P07AtanSeries.lo) = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P07AtanSeries.hi) = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P07AtanShifted.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e775c40898cc7804
  have hBridge17 : q11EdgeS000G033082P07AtanShifted.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94b33920511e403
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P07AtanSeries.lo) = q11EdgeS000G033082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P07AtanSeries.hi) = q11EdgeS000G033082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f9fdbfd285e174ad : q11EdgeS000G033082P07AtanPositive.lo = N3.frac (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce510e0ccb9fd080 : q11EdgeS000G033082P07AtanPositive.hi = N3.frac (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P07AtanPositive_exact : atanP q11EdgeS000G033082P07AtanMagnitude = q11EdgeS000G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P07AtanMagnitude q11EdgeS000G033082P07AtanReduced q11EdgeS000G033082P07AtanShifted q11EdgeS000G033082P07AtanPositive
    q11EdgeS000G033082P07AtanReduced_exact q11EdgeS000G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07AtanMagnitude = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9195721853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9195721853124999999 rfl
  have hInt7 : (1 : Int) * 9195721853125000000 < (200087149067575209467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190891427214450209466 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P07AtanShifted.lo = N3.frac (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e775c40898cc7804
  have hBridge24 : q11EdgeS000G033082P07AtanShifted.hi = N3.frac (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94b33920511e403
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (866793271918930629587690261530921680779205488512333333557169525019589489588169603881458981821626797383424050280200423043030616099206800624628458064524570673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P07AtanShifted.hi) = N3.frac (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (866793271901765192512287654293430713255421981719788444706874997417536233953946352883320373215846019066402177124164617259746357656800053349957120070936727503 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P07AtanShifted.lo) = N3.frac (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P07AtanPositive.lo = N3.frac (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9fdbfd285e174ad
  have hBridge46 : q11EdgeS000G033082P07AtanPositive.hi = N3.frac (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce510e0ccb9fd080
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P07AtanShifted.hi) = q11EdgeS000G033082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P07AtanShifted.lo) = q11EdgeS000G033082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P07AtanValue_exact : atanI q11EdgeS000G033082P07AtanArgument = q11EdgeS000G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P07AtanArgument q11EdgeS000G033082P07AtanMagnitude q11EdgeS000G033082P07AtanPositive q11EdgeS000G033082P07AtanValue
    q11EdgeS000G033082P07AtanMagnitude_exact q11EdgeS000G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07AtanArgument = N3.frac (200087149067575209467) (9195721853125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9195721853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9195721853124999999 rfl
  have hInt7 : (0 : Int) * 9195721853125000000 ≤ (200087149067575209467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200087149067575209467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P07AtanPositive.lo = N3.frac (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9fdbfd285e174ad
  have hBridge10 : q11EdgeS000G033082P07AtanPositive.hi = N3.frac (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce510e0ccb9fd080
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676612362472 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63750495745236482385899362847875093568799752178865995324596652379978097084839669114577535693172394918318522242063105242215528731732489557878182734163025742201263275114496 rfl
  have hInt13 : (548930437860689266982607070582137839204606409326944974146636807501246651988377542714263088822063999414816327800694494968453651040825849180154120828020144611943448968069971 : Int) * 1099511627776 < ((1676612362472 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296234562684162224974315798025169837611860992362173685930957204250613570051509367322719586642814794434371152285588123758297633673319774919873730169312174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P07AtanPositive.lo) = N3.frac (1676612362472) 1099511627776 := root129_rdn_cert (1676612362472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676612362474 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63750746230423848602603990731908668323706682879725969373767917211123104442656299080927589402484232581906280159968166870231548534201506915875906438645567210190240871350271 rfl
  have hInt17 : (548930437861016671713780977488159095885400548233890171810701551646049118606672814801183034168811814740073451556982657801647539523525879527020382509368904529951410192743597 : Int) * 1099511627776 ≤ (1676612362474 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296234312198974858757611170141136262856954061661313711881785939419468562693692737356369532933502956770783394367683062130281613870850757561876006464829632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G033082P07AtanPositive.hi) = N3.frac (1676612362474) 1099511627776 := root129_rup_cert (1676612362474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P07AtanValue.lo = N3.frac (209576545309) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G033082P07AtanValue.hi = N3.frac (838306181237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676612362472 : Int) * 137438953472 = (209576545309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P07AtanPositive.lo) = q11EdgeS000G033082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676612362474 : Int) * 549755813888 = (838306181237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P07AtanPositive.hi) = q11EdgeS000G033082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P07 : EV := ⟨⟨((-59995992441 : Rat) / 68719476736), ((-959935879053 : Rat) / 1099511627776)⟩, ⟨((544677052737 : Rat) / 2199023255552), ((136169263185 : Rat) / 549755813888)⟩, ⟨((209576545309 : Rat) / 137438953472), ((838306181237 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082P07AtU_exact : edge q11EdgeS000G033082P07U q11EdgeS000G033082Y = q11EdgeS000G033082P07 := by
  refine q11Edge082_exact q11EdgeS000G033082P07U q11EdgeS000G033082Y q11EdgeS000G033082P07LogArgument q11EdgeS000G033082P07AtanArgument q11EdgeS000G033082P07LogValue q11EdgeS000G033082P07AtanValue q11EdgeS000G033082P07
    q11EdgeS000G033082P07LogArgument_exact q11EdgeS000G033082P07AtanArgument_exact q11EdgeS000G033082P07LogValue_exact q11EdgeS000G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P07U = N3.frac (200087149067575209467) (156353200229316805625) := rfl
  have hBridge5 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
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
  have hInt17 : 0 < (156353200229316805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156353200229316805624 rfl
  have hInt18 : (0 : Int) * 156353200229316805625 ≤ (200087149067575209467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200087149067575209467 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P07LogValue.lo = N3.frac (544677052737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G033082P07LogValue.hi = N3.frac (136169263185) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544677052737 : Int) * (2199023255552 : Int) = (544677052737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) = N3.frac (544677052737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136169263185 : Int) * (549755813888 : Int) = (136169263185 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) = N3.frac (136169263185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P07AtanValue.lo = N3.frac (209576545309) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G033082P07AtanValue.hi = N3.frac (838306181237) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544677052737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654346202815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654346202815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68764864676849190971654537216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200087149067575209467 : Int) * (-1654346202815 : Int) * (68764864676849190971654537216000 : Int) = (-66202683058404383124231938009921 : Int) * 156353200229316805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66202683058404383124231938009921) (68764864676849190971654537216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (209576545309 : Int) * (537225505287884304466051072 : Int) = (48180190440010325143515625 : Int) * 250165120366906889 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.lo) = N3.frac (48180190440010325143515625) (537225505287884304466051072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68764864676849190971654537216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68764864676849190971654537216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66202683058404383124231938009921 : Int) * 537225505287884304466051072 + (48180190440010325143515625 : Int) * 68764864676849190971654537216000) * (68764864676849190971654537216000 : Int) = (-60035618682083061505861938009921 : Int) * 68764864676849190971654537216000 * 537225505287884304466051072 := rfl
  have hBridge57 : ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.lo)) = N3.frac (-60035618682083061505861938009921) (68764864676849190971654537216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136169263185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413586550703 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-413586550703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156353200229316805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200087149067575209467 : Int) * (-413586550703 : Int) * (85956080846061488714568171520000 : Int) = (-82753353822855413543489241105301 : Int) * 156353200229316805625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82753353822855413543489241105301) (85956080846061488714568171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (838306181237 : Int) * (2148902021151537217864204288 : Int) = (192720761760271193620390625 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.hi) = N3.frac (192720761760271193620390625) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85956080846061488714568171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82753353822855413543489241105301 : Int) * 2148902021151537217864204288 + (192720761760271193620390625 : Int) * 85956080846061488714568171520000) * (85956080846061488714568171520000 : Int) = (-75044523352444565798673616105301 : Int) * 85956080846061488714568171520000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.hi)) = N3.frac (-75044523352444565798673616105301) (85956080846061488714568171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68764864676849190971654537216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-959935879056 : Int) * 68764864676849190971654537216000 ≤ (-60035618682083061505861938009921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61728704969831733981582200930304 rfl
  have hInt80 : (-60035618682083061505861938009921 : Int) * 1099511627776 < ((-959935879056 : Int)+1) * 68764864676849190971654537216000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7036159707017456990072336285695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.lo))) = N3.frac (-959935879056) 1099511627776 := root129_rdn_cert (-959935879056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85956080846061488714568171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-959935879053 : Int)-1) * 85956080846061488714568171520000 < (-75044523352444565798673616105301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80358132849733078377015409639423 rfl
  have hInt84 : (-75044523352444565798673616105301 : Int) * 1099511627776 ≤ (-959935879053 : Int) * 85956080846061488714568171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5597947996328410337552761880576 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.hi))) = N3.frac (-959935879053) 1099511627776 := root129_rup_cert (-959935879053 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P07.g.lo = N3.frac (-59995992441) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-959935879056 : Int) * 68719476736 = (-59995992441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.lo))) = q11EdgeS000G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P07.g.hi = N3.frac (-959935879053) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-959935879053 : Int) * 1099511627776 = (-959935879053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P07AtanValue.hi))) = q11EdgeS000G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P07.l.lo = N3.frac (544677052737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544677052737 : Int) * 2199023255552 = (544677052737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.lo) = q11EdgeS000G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P07.l.hi = N3.frac (136169263185) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136169263185 : Int) * 549755813888 = (136169263185 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P07LogValue.hi) = q11EdgeS000G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P07.a.lo = N3.frac (209576545309) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209576545309 : Int) * 137438953472 = (209576545309 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G033082P07AtanValue.lo = q11EdgeS000G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P07.a.hi = N3.frac (838306181237) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838306181237 : Int) * 549755813888 = (838306181237 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082P07AtanValue.hi = q11EdgeS000G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P07_exact : edge (q11EdgeS000G033082X - pinnedEdge 7) q11EdgeS000G033082Y = q11EdgeS000G033082P07 := by
  rw [q11EdgeS000G033082P07U_exact]
  exact q11EdgeS000G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
