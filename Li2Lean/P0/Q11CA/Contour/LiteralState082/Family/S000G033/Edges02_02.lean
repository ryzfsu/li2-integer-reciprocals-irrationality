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
def q11EdgeS000G033082P02U : Rat := ((2382463193687185703861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082P02LogArgument : Rat := ((5681542792499747145662110167936937990307321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082P02AtanArgument : Rat := ((2382463193687185703861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082P02U_exact : q11EdgeS000G033082X - pinnedEdge 2 = q11EdgeS000G033082P02U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (16 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (2382463193687185703861 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 2) = N3.frac (2382463193687185703861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P02U = N3.frac (2382463193687185703861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382463193687185703861 : Int) * 1250825601834534445000 = (2382463193687185703861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 2) = q11EdgeS000G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P02LogArgument_exact : q11EdgeS000G033082P02U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P02LogArgument := by
  have hBridge1 : q11EdgeS000G033082P02U = N3.frac (2382463193687185703861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382463193687185703861 : Int) * (2382463193687185703861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (5676130869274144541881485167936937990307321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082P02U * q11EdgeS000G033082P02U) = N3.frac (5676130869274144541881485167936937990307321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02U ^ 2) = (q11EdgeS000G033082P02U * q11EdgeS000G033082P02U) := pow_two q11EdgeS000G033082P02U
  have hBridge8 : (q11EdgeS000G033082P02U ^ 2) = N3.frac (5676130869274144541881485167936937990307321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5676130869274144541881485167936937990307321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P02U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P02LogArgument = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 = (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P02U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P02AtanArgument_exact : q11EdgeS000G033082P02U / q11EdgeS000G033082Y = q11EdgeS000G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P02U = N3.frac (2382463193687185703861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382463193687185703861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (2382463193687185703861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P02U / q11EdgeS000G033082Y) = N3.frac (2382463193687185703861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P02AtanArgument = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382463193687185703861 : Int) * 73565774825000000000 = (2382463193687185703861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P02U / q11EdgeS000G033082Y) = q11EdgeS000G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P02LogK : Int := 2
def q11EdgeS000G033082P02LogDown : Rat := ((998188572697 : Rat) / 1099511627776)
def q11EdgeS000G033082P02LogUp : Rat := ((499094286349 : Rat) / 549755813888)
def q11EdgeS000G033082P02LogY : Rat := ((-101323055079 : Rat) / 2097700200473)
theorem q11EdgeS000G033082P02LogK_exact : logRed q11EdgeS000G033082P02LogArgument = q11EdgeS000G033082P02LogK := by
  have hBridge1 : q11EdgeS000G033082P02LogArgument = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (192782561160173806601936642426393737667081 : Int) * 5681542792499747145662110167936937990307321 + (-700068447496523298562224836544100624996911 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P02LogArgument.num = (5681542792499747145662110167936937990307321 : Int) ∧ q11EdgeS000G033082P02LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (192782561160173806601936642426393737667081) (-700068447496523298562224836544100624996911) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5681542792499747145662110167936937990307321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5681542792499747145662110167936937990307321 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5681542792499747145662110167936937990307321 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5681542792499747145662110167936937990307321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P02LogArgument / pow2z (2 : Int)) = N3.frac (5681542792499747145662110167936937990307321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6258258744818901196564402519565832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258258744818901196564402519565832099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5681542792499747145662110167936937990307321 : Int) * 3 ≤ (4 : Int) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7988406601776363349271279574452514429078037 rfl
  have hBridge42 : (q11EdgeS000G033082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6258258744818901196564402519565832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258258744818901196564402519565832099999999 rfl
  have hInt45 : (2 : Int) * 6258258744818901196564402519565832100000000 ≤ (5681542792499747145662110167936937990307321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4528110887861439043857525464679149770921963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5681542792499747145662110167936937990307321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G033082P02LogDown_exact : rdn (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK) = q11EdgeS000G033082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogArgument = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5681542792499747145662110167936937990307321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK) = N3.frac (5681542792499747145662110167936937990307321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998188572697 : Int) * 6258258744818901196564402519565832100000000 ≤ (5681542792499747145662110167936937990307321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099859048870136991374853411830449499748096 rfl
  have hInt18 : (5681542792499747145662110167936937990307321 : Int) * 1099511627776 < ((998188572697 : Int)+1) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5158399695948764205189549107735382600251903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK)) = N3.frac (998188572697) 1099511627776 := root129_rdn_cert (998188572697 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P02LogDown = N3.frac (998188572697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998188572697 : Int) * 1099511627776 = (998188572697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK)) = q11EdgeS000G033082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P02LogUp_exact : rup (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK) = q11EdgeS000G033082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogArgument = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5681542792499747145662110167936937990307321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (5681542792499747145662110167936937990307321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK) = N3.frac (5681542792499747145662110167936937990307321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998188572698 : Int)-1) * 6258258744818901196564402519565832100000000 < (5681542792499747145662110167936937990307321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099859048870136991374853411830449499748095 rfl
  have hInt18 : (5681542792499747145662110167936937990307321 : Int) * 1099511627776 ≤ (998188572698 : Int) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5158399695948764205189549107735382600251904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK)) = N3.frac (998188572698) 1099511627776 := root129_rup_cert (998188572698 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P02LogUp = N3.frac (499094286349) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998188572698 : Int) * 549755813888 = (499094286349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P02LogArgument / pow2z q11EdgeS000G033082P02LogK)) = q11EdgeS000G033082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P02LogY_exact : logCoordinate q11EdgeS000G033082P02LogDown = q11EdgeS000G033082P02LogY := by
  have hBridge1 : q11EdgeS000G033082P02LogDown = N3.frac (998188572697) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998188572697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101323055079 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P02LogDown - (1 : Rat)) = N3.frac (-101323055079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998188572697 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097700200473 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P02LogDown + (1 : Rat)) = N3.frac (2097700200473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101323055079 : Int) * 1099511627776 * (2097700200473 : Int) = (-101323055079 : Int) * 1099511627776 * (2097700200473 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P02LogDown - (1 : Rat)) / (q11EdgeS000G033082P02LogDown + (1 : Rat))) = N3.frac (-101323055079) (2097700200473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P02LogDown = ((q11EdgeS000G033082P02LogDown - (1 : Rat)) / (q11EdgeS000G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P02LogDown = N3.frac (-101323055079) (2097700200473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt23 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101323055079 : Int) * 2097700200473 = (-101323055079 : Int) * 2097700200473 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P02LogDown = q11EdgeS000G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P02LogH0 : Rat := ((635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628 : Rat) / 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865)
def q11EdgeS000G033082P02LogH1 : Rat := ((144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329 : Rat) / 433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555)
def q11EdgeS000G033082P02LogH2 : Rat := ((6571669294667862706471282517437000153942745544976001755493118298249561375328 : Rat) / 32803580376379960283605928392595749112613690107057860160074938986445079053265)
def q11EdgeS000G033082P02LogH3 : Rat := ((213380746469162478357134488937452792648252324264535 : Rat) / 1490954547634398031891869402238135458118158536438957)
def q11EdgeS000G033082P02LogH4 : Rat := ((48496204695123986892927188 : Rat) / 435634266975381974552949171)
def q11EdgeS000G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P02LogP1 : Rat := ((10266361490542067696241 : Rat) / 4400346131064464389423729)
def q11EdgeS000G033082P02LogP2 : Rat := ((105398178254485145943617077705488025045530081 : Rat) / 19363046073174000414180122106988772183352708265441)
def q11EdgeS000G033082P02LogP3 : Rat := ((1082055798405134669766987103549170997374064096234024090142336125521 : Rat) / 85204104873714182554820593227521426266529065213137299117077763601156049489)
def q11EdgeS000G033082P02LogP4 : Rat := ((11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561 : Rat) / 374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481)
def q11EdgeS000G033082P02LogP5 : Rat := ((114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201 : Rat) / 1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649)
def q11EdgeS000G033082P02LogP6 : Rat := ((1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441 : Rat) / 7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121)
theorem q11EdgeS000G033082P02LogH6_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 6 0 = q11EdgeS000G033082P02LogH6 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P02LogH5_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 5 1 = q11EdgeS000G033082P02LogH5 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4400346131064464389423729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH6)) = q11EdgeS000G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 5 0 q11EdgeS000G033082P02LogH6 q11EdgeS000G033082P02LogH5 q11EdgeS000G033082P02LogH6_exact hBridge32
theorem q11EdgeS000G033082P02LogH4_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 4 2 = q11EdgeS000G033082P02LogH4 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH4 = N3.frac (48496204695123986892927188) (435634266975381974552949171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48403807441709108283661019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (1 : Int) * (48403807441709108283661019 : Int) = (10266361490542067696241 : Int) * 4400346131064464389423729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH5) = N3.frac (10266361490542067696241) (48403807441709108283661019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48403807441709108283661019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435634266975381974552949171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48403807441709108283661019 + (10266361490542067696241 : Int) * 9) * (435634266975381974552949171 : Int) = (48496204695123986892927188 : Int) * 9 * 48403807441709108283661019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH5)) = N3.frac (48496204695123986892927188) (435634266975381974552949171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435634266975381974552949171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435634266975381974552949171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48496204695123986892927188 : Int) * 435634266975381974552949171 = (48496204695123986892927188 : Int) * 435634266975381974552949171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH5)) = q11EdgeS000G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 4 1 q11EdgeS000G033082P02LogH5 q11EdgeS000G033082P02LogH4 q11EdgeS000G033082P02LogH5_exact hBridge32
theorem q11EdgeS000G033082P02LogH3_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 3 3 = q11EdgeS000G033082P02LogH3 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH3 = N3.frac (213380746469162478357134488937452792648252324264535) (1490954547634398031891869402238135458118158536438957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH4 = N3.frac (48496204695123986892927188) (435634266975381974552949171) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435634266975381974552949171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212993506804914004555981343176876494016879790919851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (48496204695123986892927188 : Int) * (212993506804914004555981343176876494016879790919851 : Int) = (55319952035496257307592251510899804481790477812 : Int) * 4400346131064464389423729 * 435634266975381974552949171 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH4) = N3.frac (55319952035496257307592251510899804481790477812) (212993506804914004555981343176876494016879790919851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212993506804914004555981343176876494016879790919851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1490954547634398031891869402238135458118158536438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212993506804914004555981343176876494016879790919851 + (55319952035496257307592251510899804481790477812 : Int) * 7) * (1490954547634398031891869402238135458118158536438957 : Int) = (213380746469162478357134488937452792648252324264535 : Int) * 7 * 212993506804914004555981343176876494016879790919851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH4)) = N3.frac (213380746469162478357134488937452792648252324264535) (1490954547634398031891869402238135458118158536438957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1490954547634398031891869402238135458118158536438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1490954547634398031891869402238135458118158536438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213380746469162478357134488937452792648252324264535 : Int) * 1490954547634398031891869402238135458118158536438957 = (213380746469162478357134488937452792648252324264535 : Int) * 1490954547634398031891869402238135458118158536438957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH4)) = q11EdgeS000G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 3 2 q11EdgeS000G033082P02LogH4 q11EdgeS000G033082P02LogH3 q11EdgeS000G033082P02LogH4_exact hBridge32
theorem q11EdgeS000G033082P02LogH2_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 2 4 = q11EdgeS000G033082P02LogH2 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH2 = N3.frac (6571669294667862706471282517437000153942745544976001755493118298249561375328) (32803580376379960283605928392595749112613690107057860160074938986445079053265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH3 = N3.frac (213380746469162478357134488937452792648252324264535) (1490954547634398031891869402238135458118158536438957) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1490954547634398031891869402238135458118158536438957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6560716075275992056721185678519149822522738021411572032014987797289015810653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (213380746469162478357134488937452792648252324264535 : Int) * (6560716075275992056721185678519149822522738021411572032014987797289015810653 : Int) = (2190643878374129950019367783570066284001504712885944695626100192109112935 : Int) * 4400346131064464389423729 * 1490954547634398031891869402238135458118158536438957 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH3) = N3.frac (2190643878374129950019367783570066284001504712885944695626100192109112935) (6560716075275992056721185678519149822522738021411572032014987797289015810653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6560716075275992056721185678519149822522738021411572032014987797289015810653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32803580376379960283605928392595749112613690107057860160074938986445079053265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6560716075275992056721185678519149822522738021411572032014987797289015810653 + (2190643878374129950019367783570066284001504712885944695626100192109112935 : Int) * 5) * (32803580376379960283605928392595749112613690107057860160074938986445079053265 : Int) = (6571669294667862706471282517437000153942745544976001755493118298249561375328 : Int) * 5 * 6560716075275992056721185678519149822522738021411572032014987797289015810653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH3)) = N3.frac (6571669294667862706471282517437000153942745544976001755493118298249561375328) (32803580376379960283605928392595749112613690107057860160074938986445079053265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32803580376379960283605928392595749112613690107057860160074938986445079053265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32803580376379960283605928392595749112613690107057860160074938986445079053265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6571669294667862706471282517437000153942745544976001755493118298249561375328 : Int) * 32803580376379960283605928392595749112613690107057860160074938986445079053265 = (6571669294667862706471282517437000153942745544976001755493118298249561375328 : Int) * 32803580376379960283605928392595749112613690107057860160074938986445079053265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH3)) = q11EdgeS000G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 2 3 q11EdgeS000G033082P02LogH3 q11EdgeS000G033082P02LogH2 q11EdgeS000G033082P02LogH3_exact hBridge32
theorem q11EdgeS000G033082P02LogH1_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 1 5 = q11EdgeS000G033082P02LogH1 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH1 = N3.frac (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329) (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH2 = N3.frac (6571669294667862706471282517437000153942745544976001755493118298249561375328) (32803580376379960283605928392595749112613690107057860160074938986445079053265) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32803580376379960283605928392595749112613690107057860160074938986445079053265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (6571669294667862706471282517437000153942745544976001755493118298249561375328 : Int) * (144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185 : Int) = (67467132575355897665342274350481639198213608113112393827346552980394957715920237396332784495742048 : Int) * 4400346131064464389423729 * 32803580376379960283605928392595749112613690107057860160074938986445079053265 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH2) = N3.frac (67467132575355897665342274350481639198213608113112393827346552980394957715920237396332784495742048) (144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185 + (67467132575355897665342274350481639198213608113112393827346552980394957715920237396332784495742048 : Int) * 3) * (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 : Int) = (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329 : Int) * 3 * 144347107994265744799774562211851780736354828082633168650050314277304858219765640792727813582245925185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH2)) = N3.frac (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329) (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329 : Int) * 433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 = (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329 : Int) * 433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH2)) = q11EdgeS000G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 1 4 q11EdgeS000G033082P02LogH2 q11EdgeS000G033082P02LogH1 q11EdgeS000G033082P02LogH2_exact hBridge32
theorem q11EdgeS000G033082P02LogH0_exact : hsum (q11EdgeS000G033082P02LogY ^ 2) 0 6 = q11EdgeS000G033082P02LogH0 := by
  have hBridge1 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt2 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge6 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge8 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P02LogH0 = N3.frac (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628) (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P02LogH1 = N3.frac (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329) (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555) := rfl
  have hInt19 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10266361490542067696241 : Int) * (144549509391991812492770589034903225653949468906972505831532353936246043092913401504916811935733151329 : Int) * (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) = (494665838899564559239988224361612312798652487021037028550357410906050657709014452627371193859089499466913680432747352484763 : Int) * 4400346131064464389423729 * 433041323982797234399323686635555342209064484247899505950150942831914574659296922378183440746737775555 := rfl
  have hBridge23 : ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH1) = N3.frac (494665838899564559239988224361612312798652487021037028550357410906050657709014452627371193859089499466913680432747352484763) (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 + (494665838899564559239988224361612312798652487021037028550357410906050657709014452627371193859089499466913680432747352484763 : Int) * 1) * (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) = (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628 : Int) * 1 * 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH1)) = N3.frac (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628) (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628 : Int) * 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 = (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628 : Int) * 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P02LogY ^ 2) * q11EdgeS000G033082P02LogH1)) = q11EdgeS000G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 0 5 q11EdgeS000G033082P02LogH1 q11EdgeS000G033082P02LogH0 q11EdgeS000G033082P02LogH1_exact hBridge32
theorem q11EdgeS000G033082P02LogP0_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P02LogP0 := by
  have hBridge1 : q11EdgeS000G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P02LogP1_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P02LogP1 := by
  have hBridge1 : q11EdgeS000G033082P02LogP1 = N3.frac (10266361490542067696241) (4400346131064464389423729) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10266361490542067696241 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 1 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP0 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10266361490542067696241 : Int) * 4400346131064464389423729 = (10266361490542067696241 : Int) * 4400346131064464389423729 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP0 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 0 q11EdgeS000G033082P02LogP0 q11EdgeS000G033082P02LogP1 q11EdgeS000G033082P02LogP0_exact hBridge19
theorem q11EdgeS000G033082P02LogP2_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P02LogP2 := by
  have hBridge1 : q11EdgeS000G033082P02LogP2 = N3.frac (105398178254485145943617077705488025045530081) (19363046073174000414180122106988772183352708265441) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP1 = N3.frac (10266361490542067696241) (4400346131064464389423729) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19363046073174000414180122106988772183352708265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10266361490542067696241 : Int) * (10266361490542067696241 : Int) * (19363046073174000414180122106988772183352708265441 : Int) = (105398178254485145943617077705488025045530081 : Int) * 4400346131064464389423729 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP1 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (105398178254485145943617077705488025045530081) (19363046073174000414180122106988772183352708265441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19363046073174000414180122106988772183352708265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19363046073174000414180122106988772183352708265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105398178254485145943617077705488025045530081 : Int) * 19363046073174000414180122106988772183352708265441 = (105398178254485145943617077705488025045530081 : Int) * 19363046073174000414180122106988772183352708265441 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP1 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 1 q11EdgeS000G033082P02LogP1 q11EdgeS000G033082P02LogP2 q11EdgeS000G033082P02LogP1_exact hBridge19
theorem q11EdgeS000G033082P02LogP3_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P02LogP3 := by
  have hBridge1 : q11EdgeS000G033082P02LogP3 = N3.frac (1082055798405134669766987103549170997374064096234024090142336125521) (85204104873714182554820593227521426266529065213137299117077763601156049489) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP2 = N3.frac (105398178254485145943617077705488025045530081) (19363046073174000414180122106988772183352708265441) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (19363046073174000414180122106988772183352708265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85204104873714182554820593227521426266529065213137299117077763601156049489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105398178254485145943617077705488025045530081 : Int) * (10266361490542067696241 : Int) * (85204104873714182554820593227521426266529065213137299117077763601156049489 : Int) = (1082055798405134669766987103549170997374064096234024090142336125521 : Int) * 19363046073174000414180122106988772183352708265441 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP2 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (1082055798405134669766987103549170997374064096234024090142336125521) (85204104873714182554820593227521426266529065213137299117077763601156049489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85204104873714182554820593227521426266529065213137299117077763601156049489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85204104873714182554820593227521426266529065213137299117077763601156049489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082055798405134669766987103549170997374064096234024090142336125521 : Int) * 85204104873714182554820593227521426266529065213137299117077763601156049489 = (1082055798405134669766987103549170997374064096234024090142336125521 : Int) * 85204104873714182554820593227521426266529065213137299117077763601156049489 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP2 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 2 q11EdgeS000G033082P02LogP2 q11EdgeS000G033082P02LogP3 q11EdgeS000G033082P02LogP2_exact hBridge19
theorem q11EdgeS000G033082P02LogP4_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P02LogP4 := by
  have hBridge1 : q11EdgeS000G033082P02LogP4 = N3.frac (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561) (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP3 = N3.frac (1082055798405134669766987103549170997374064096234024090142336125521) (85204104873714182554820593227521426266529065213137299117077763601156049489) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (85204104873714182554820593227521426266529065213137299117077763601156049489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1082055798405134669766987103549170997374064096234024090142336125521 : Int) * (10266361490542067696241 : Int) * (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 : Int) = (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561 : Int) * 85204104873714182554820593227521426266529065213137299117077763601156049489 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP3 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561) (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561 : Int) * 374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 = (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561 : Int) * 374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP3 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 3 q11EdgeS000G033082P02LogP3 q11EdgeS000G033082P02LogP4 q11EdgeS000G033082P02LogP3_exact hBridge19
theorem q11EdgeS000G033082P02LogP5_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P02LogP5 := by
  have hBridge1 : q11EdgeS000G033082P02LogP5 = N3.frac (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201) (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP4 = N3.frac (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561) (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11108775979364225485805350945629800460362439199580570131938617380228952847633038275866561 : Int) * (10266361490542067696241 : Int) * (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 : Int) = (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201 : Int) * 374927553231859077402011849900913716198324228786060178311818998122869761609780885175916398914924481 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP4 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201) (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201 : Int) * 1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 = (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201 : Int) * 1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP4 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 4 q11EdgeS000G033082P02LogP4 q11EdgeS000G033082P02LogP5 q11EdgeS000G033082P02LogP4_exact hBridge19
theorem q11EdgeS000G033082P02LogP6_exact : (q11EdgeS000G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P02LogP6 := by
  have hBridge1 : q11EdgeS000G033082P02LogP6 = N3.frac (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441) (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121) := rfl
  have hBridge2 : q11EdgeS000G033082P02LogP5 = N3.frac (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201) (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649) := rfl
  have hBridge3 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hInt4 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge8 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge10 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge9.trans hBridge8
  have hInt11 : (1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114046709921603627814339920849090632876297274023425578007582912181112508636489133018296715977094251349197297201 : Int) * (10266361490542067696241 : Int) * (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 : Int) = (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441 : Int) * 1649811008293277112980396823289845220721227241225407374651172148213657174604963348205954642748635990991369760444629144409649 * 4400346131064464389423729 := rfl
  have hBridge15 : (q11EdgeS000G033082P02LogP5 * (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441) (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441 : Int) * 7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 = (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441 : Int) * 7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 := rfl
  have hBridge19 : (q11EdgeS000G033082P02LogP5 * (q11EdgeS000G033082P02LogY ^ 2)) = q11EdgeS000G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02LogY ^ 2) 5 q11EdgeS000G033082P02LogP5 q11EdgeS000G033082P02LogP6 q11EdgeS000G033082P02LogP5_exact hBridge19
def q11EdgeS000G033082P02LogPositive : QI := ⟨((708973445483 : Rat) / 549755813888), ((177243361371 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P02LogPositive_exact : logPos q11EdgeS000G033082P02LogArgument q11EdgeS000G033082P02LogK = q11EdgeS000G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P02LogArgument q11EdgeS000G033082P02LogK q11EdgeS000G033082P02LogDown q11EdgeS000G033082P02LogUp q11EdgeS000G033082P02LogY q11EdgeS000G033082P02LogH0 q11EdgeS000G033082P02LogP6 q11EdgeS000G033082P02LogPositive
    q11EdgeS000G033082P02LogDown_exact q11EdgeS000G033082P02LogUp_exact q11EdgeS000G033082P02LogY_exact q11EdgeS000G033082P02LogH0_exact q11EdgeS000G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02LogDown = N3.frac (998188572697) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P02LogUp = N3.frac (499094286349) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G033082P02LogY = N3.frac (-101323055079) (2097700200473) := rfl
  have hBridge7 : q11EdgeS000G033082P02LogH0 = N3.frac (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628) (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865) := rfl
  have hBridge8 : q11EdgeS000G033082P02LogP6 = N3.frac (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441) (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998188572697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998188572696 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097700200473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097700200472 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101323055079 : Int) * 1 < (0 : Int) * 2097700200473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101323055078 rfl
  have hBridge16 : q11EdgeS000G033082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P02LogY) = N3.frac (101323055079) (2097700200473) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101323055079) (2097700200473))
  have hInt18 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101323055079 : Int) * (635671904031811253056692765190952022290471140358802876269251634473164062880619903511919908652083946031144271451614967950199628 : Int) * (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) = (-64408219344388013761595288157023645706983843091434923654733005393835177490656469885201926437391750311845294465687310681118896636889310612 : Int) * 2097700200473 * 635177238192911688497452776966590409977672487871781839240701277062258012222910889059292537458224856531677357771182220597714865 := rfl
  have hBridge22 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0) = N3.frac (-64408219344388013761595288157023645706983843091434923654733005393835177490656469885201926437391750311845294465687310681118896636889310612) (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64408219344388013761595288157023645706983843091434923654733005393835177490656469885201926437391750311845294465687310681118896636889310612 : Int) * (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) = (-128816438688776027523190576314047291413967686182869847309466010787670354981312939770403852874783500623690588931374621362237793273778621224 : Int) * 1 * 1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) = N3.frac (-128816438688776027523190576314047291413967686182869847309466010787670354981312939770403852874783500623690588931374621362237793273778621224) (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15228756977955751533505471680776115638457153353541301929123451142801605385887725465232362061861626696430786145217156482431928876778539989606128573314495041410233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101323055079 : Int) * (1170844750862173440948501509420419405839691111809140870802186733735909668057757918131538750746367651883259052550615174408329867521441 : Int) * (15228756977955751533505471680776115638457153353541301929123451142801605385887725465232362061861626696430786145217156482431928876778539989606128573314495041410233 : Int) = (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 2097700200473 * 7259739487330884916728311850837228376586484728092171918911889232387107451755319297081678322928125215264689834322825631039760759567422051221017161121 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) = N3.frac (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839) (15228756977955751533505471680776115638457153353541301929123451142801605385887725465232362061861626696430786145217156482431928876778539989606128573314495041410233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097700200473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101323055079 : Int) * (-101323055079 : Int) * (4400346131064464389423729 : Int) = (10266361490542067696241 : Int) * 2097700200473 * 2097700200473 := rfl
  have hBridge37 : (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) = N3.frac (10266361490542067696241) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P02LogY ^ 2) = (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogY) := pow_two q11EdgeS000G033082P02LogY
  have hBridge39 : (q11EdgeS000G033082P02LogY ^ 2) = N3.frac (10266361490542067696241) (4400346131064464389423729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4400346131064464389423729 - (10266361490542067696241 : Int) * 1) * (4400346131064464389423729 : Int) = (4390079769573922321727488 : Int) * 1 * 4400346131064464389423729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2)) = N3.frac (4390079769573922321727488) (4400346131064464389423729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15228756977955751533505471680776115638457153353541301929123451142801605385887725465232362061861626696430786145217156482431928876778539989606128573314495041410233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4400346131064464389423729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15193227062914843514217692056381778928924930495350512315243171020846931956821790607521279823320236641378718479343299939941404163102621375777072706088358983499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4390079769573922321727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 4400346131064464389423729 * (15193227062914843514217692056381778928924930495350512315243171020846931956821790607521279823320236641378718479343299939941404163102621375777072706088358983499776 : Int) = (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 15228756977955751533505471680776115638457153353541301929123451142801605385887725465232362061861626696430786145217156482431928876778539989606128573314495041410233 * (4390079769573922321727488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))) = N3.frac (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839) (15193227062914843514217692056381778928924930495350512315243171020846931956821790607521279823320236641378718479343299939941404163102621375777072706088358983499776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15193227062914843514217692056381778928924930495350512315243171020846931956821790607521279823320236641378718479343299939941404163102621375777072706088358983499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * (7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 : Int) = (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 1 * 15193227062914843514217692056381778928924930495350512315243171020846931956821790607521279823320236641378718479343299939941404163102621375777072706088358983499776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2)))) = N3.frac (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839) (7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G033082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G033082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499094286349 : Int) * 1099511627776 - (998188572697 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998188572697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998188572697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998188572697 : Int) = (1 : Int) * 1099511627776 * (998188572697 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) / q11EdgeS000G033082P02LogDown) = N3.frac (1) (998188572697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128816438688776027523190576314047291413967686182869847309466010787670354981312939770403852874783500623690588931374621362237793273778621224 : Int) * 7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 - (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145) * (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) = (-282757220738077623359260902078842091597241117737509784313879871704293867217520858103990466007276964764751721302342353261008802146184329402420025132266068983305671 : Int) * 1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 * 7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) = N3.frac (-282757220738077623359260902078842091597241117737509784313879871704293867217520858103990466007276964764751721302342353261008802146184329402420025132266068983305671) (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-282757220738077623359260902078842091597241117737509784313879871704293867217520858103990466007276964764751721302342353261008802146184329402420025132266068983305671 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) * (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Int) = (359700454963161294374634774296382135219075179631337103946924186701426159938009777510544743841907405937629471120228365207467077571422174925710274550928618070696276119122978487017 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogK : Rat) * L2.lo)) = N3.frac (359700454963161294374634774296382135219075179631337103946924186701426159938009777510544743841907405937629471120228365207467077571422174925710274550928618070696276119122978487017) (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128816438688776027523190576314047291413967686182869847309466010787670354981312939770403852874783500623690588931374621362237793273778621224 : Int) * 7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 + (118633567180566032294875972441519792825175476766184327787959989335966682736784812492090273608897061950951355059611336751908398403275739656448839 : Int) * 1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145) * (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) = (-282757220738077532011414173042997224542742337767269308928762761742361470488329069409644758682971345855241042451604651028465406245455030432953254609946533517699641 : Int) * 1332411419893157321208691618392667259833442837262573425294939726994605748742050656343292618209671143409211256871563888610039782196192131145 * 7596613531457421757108846028190889464462465247675256157621585510423465978410895303760639911660118320689359239671649969970702081551310687888536353044179491749888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) = N3.frac (-282757220738077532011414173042997224542742337767269308928762761742361470488329069409644758682971345855241042451604651028465406245455030432953254609946533517699641) (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998188572697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-282757220738077532011414173042997224542742337767269308928762761742361470488329069409644758682971345855241042451604651028465406245455030432953254609946533517699641 : Int) * 998188572697 + (1 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) * (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) = (-282757220735147528313106059374504784124466078968065688375481121792823952264081773379303279919978820162226641616093617022235174092390220058915951181338370684332601 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 * 998188572697 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) / q11EdgeS000G033082P02LogDown)) = N3.frac (-282757220735147528313106059374504784124466078968065688375481121792823952264081773379303279919978820162226641616093617022235174092390220058915951181338370684332601) (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-282757220735147528313106059374504784124466078968065688375481121792823952264081773379303279919978820162226641616093617022235174092390220058915951181338370684332601 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880) * (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Int) = (359700454963440730014207321743926187555362568453048747244695149240353225042952834148090639884795526015374982405841141710620347784391123272838333418738124251330511786527536497943 : Int) * 2924696209611107376486905720853492443818049120354973620684310421513034401688194691947846365989145553465403307273585238438720301397254614837086495922009104323706880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) / q11EdgeS000G033082P02LogDown)) + ((q11EdgeS000G033082P02LogK : Rat) * L2.hi)) = N3.frac (359700454963440730014207321743926187555362568453048747244695149240353225042952834148090639884795526015374982405841141710620347784391123272838333418738124251330511786527536497943) (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417946890966 : Int) * 278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 ≤ (359700454963161294374634774296382135219075179631337103946924186701426159938009777510544743841907405937629471120228365207467077571422174925710274550928618070696276119122978487017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79996320924381727792252266151365668744669451713247982568402585846800785599628393974762450785862660146450533110243064797749803983390548607108113531939510430462157785491352584192 rfl
  have hInt115 : (359700454963161294374634774296382135219075179631337103946924186701426159938009777510544743841907405937629471120228365207467077571422174925710274550928618070696276119122978487017 : Int) * 1099511627776 < ((1417946890966 : Int)+1) * 278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198924444915300601050569400647559010421938321147753377436433536810310802085784460405639767650297003384414497872116367273813945463216527545415546738943010657537842214508647415807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogK : Rat) * L2.lo))) = N3.frac (1417946890966) 1099511627776 := root129_rdn_cert (1417946890966 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417946890968 : Int)-1) * 278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 < (359700454963440730014207321743926187555362568453048747244695149240353225042952834148090639884795526015374982405841141710620347784391123272838333418738124251330511786527536497943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108318290009738683841585557091123625478857251676278316165581581267957665251264935618754247284217782537067844732820961405248637430420172922966201416938136084045481500558405664767 rfl
  have hInt119 : (359700454963440730014207321743926187555362568453048747244695149240353225042952834148090639884795526015374982405841141710620347784391123272838333418738124251330511786527536497943 : Int) * 1099511627776 ≤ (1417946890968 : Int) * 278920765839682328842821666798924679166607772861001360004836122657111587685412854380402218436159663530865030982359432071563749446607076152523660270882521088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170602475829943645001236109707801053687750521184723043839254541389153922434147918761647971151941880993797186249538470666315112016186903229557458853944385003954518499441594335232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) / q11EdgeS000G033082P02LogDown)) + ((q11EdgeS000G033082P02LogK : Rat) * L2.hi))) = N3.frac (1417946890968) 1099511627776 := root129_rup_cert (1417946890968 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P02LogPositive.lo = N3.frac (708973445483) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G033082P02LogPositive.hi = N3.frac (177243361371) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417946890966 : Int) * 549755813888 = (708973445483 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogK : Rat) * L2.lo))) = q11EdgeS000G033082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417946890968 : Int) * 137438953472 = (177243361371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P02LogY * q11EdgeS000G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P02LogY) * q11EdgeS000G033082P02LogP6) / ((1 : Rat) - (q11EdgeS000G033082P02LogY ^ 2))))) + ((q11EdgeS000G033082P02LogUp - q11EdgeS000G033082P02LogDown) / q11EdgeS000G033082P02LogDown)) + ((q11EdgeS000G033082P02LogK : Rat) * L2.hi))) = q11EdgeS000G033082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P02LogValue : QI := ⟨((708973445483 : Rat) / 549755813888), ((177243361371 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P02LogValue_exact : logI q11EdgeS000G033082P02LogArgument = q11EdgeS000G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P02LogArgument q11EdgeS000G033082P02LogK q11EdgeS000G033082P02LogPositive q11EdgeS000G033082P02LogValue q11EdgeS000G033082P02LogK_exact q11EdgeS000G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02LogArgument = N3.frac (5681542792499747145662110167936937990307321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (5681542792499747145662110167936937990307321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5681542792499747145662110167936937990307320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P02LogPositive.lo = N3.frac (708973445483) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082P02LogPositive.hi = N3.frac (177243361371) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G033082P02LogValue.lo = N3.frac (708973445483) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082P02LogValue.hi = N3.frac (177243361371) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708973445483 : Int) * 549755813888 = (708973445483 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082P02LogPositive.lo = q11EdgeS000G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177243361371 : Int) * 137438953472 = (177243361371 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G033082P02LogPositive.hi = q11EdgeS000G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P02AtanMagnitude : Rat := ((2382463193687185703861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082P02AtanReduced : Rat := ((73565774825000000000 : Rat) / 2382463193687185703861)
def q11EdgeS000G033082P02AtanRatio : Rat := ((73565774825000000000 : Rat) / 2382463193687185703861)
def q11EdgeS000G033082P02AtanDown : Rat := ((33950755269 : Rat) / 1099511627776)
def q11EdgeS000G033082P02AtanUp : Rat := ((16975377635 : Rat) / 549755813888)
def q11EdgeS000G033082P02AtanIndex : Nat := 0
theorem q11EdgeS000G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P02AtanArgument = q11EdgeS000G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P02AtanArgument = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (2382463193687185703861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382463193687185703861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P02AtanMagnitude = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382463193687185703861 : Int) * 73565774825000000000 = (2382463193687185703861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082P02AtanArgument = q11EdgeS000G033082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P02AtanMagnitude = q11EdgeS000G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P02AtanMagnitude = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (2382463193687185703861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2308897418862185703860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (2382463193687185703861 : Int) = (73565774825000000000 : Int) * 1 * (2382463193687185703861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P02AtanMagnitude) = N3.frac (73565774825000000000) (2382463193687185703861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P02AtanReduced = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hInt14 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 2382463193687185703861 = (73565774825000000000 : Int) * 2382463193687185703861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P02AtanMagnitude) = q11EdgeS000G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P02AtanIndex_exact : atIdx q11EdgeS000G033082P02AtanReduced = q11EdgeS000G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P02AtanReduced = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382463193687185703861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382463193687185703860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 2382463193687185703861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1793936995087185703860 rfl
  have hBridge13 : q11EdgeS000G033082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P02AtanIndex]
theorem q11EdgeS000G033082P02AtanRatio_exact : (q11EdgeS000G033082P02AtanReduced - (q11EdgeS000G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P02AtanReduced * ((q11EdgeS000G033082P02AtanIndex : Rat) / 4)) = q11EdgeS000G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P02AtanReduced = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 2382463193687185703861) * (2382463193687185703861 : Int) = (73565774825000000000 : Int) * 2382463193687185703861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P02AtanReduced - ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (2382463193687185703861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382463193687185703861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P02AtanReduced * ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P02AtanReduced * ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (2382463193687185703861 : Int) = (73565774825000000000 : Int) * 2382463193687185703861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P02AtanReduced - ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P02AtanReduced * ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (2382463193687185703861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P02AtanRatio = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hInt35 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382463193687185703861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 2382463193687185703861 = (73565774825000000000 : Int) * 2382463193687185703861 := rfl
  have hBridge38 : ((q11EdgeS000G033082P02AtanReduced - ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P02AtanReduced * ((q11EdgeS000G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P02AtanDown_exact : rdn q11EdgeS000G033082P02AtanRatio = q11EdgeS000G033082P02AtanDown := by
  have hBridge1 : q11EdgeS000G033082P02AtanRatio = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hInt2 : 0 < (2382463193687185703861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33950755269 : Int) * 2382463193687185703861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164643966059680606391 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((33950755269 : Int)+1) * 2382463193687185703861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217819227627505097469 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P02AtanRatio) = N3.frac (33950755269) 1099511627776 := root129_rdn_cert (33950755269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33950755269 : Int) * 1099511627776 = (33950755269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P02AtanRatio) = q11EdgeS000G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P02AtanUp_exact : rup q11EdgeS000G033082P02AtanRatio = q11EdgeS000G033082P02AtanUp := by
  have hBridge1 : q11EdgeS000G033082P02AtanRatio = N3.frac (73565774825000000000) (2382463193687185703861) := rfl
  have hInt2 : 0 < (2382463193687185703861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33950755270 : Int)-1) * 2382463193687185703861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164643966059680606390 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (33950755270 : Int) * 2382463193687185703861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217819227627505097470 rfl
  have hBridge5 : (rup q11EdgeS000G033082P02AtanRatio) = N3.frac (33950755270) 1099511627776 := root129_rup_cert (33950755270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P02AtanUp = N3.frac (16975377635) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33950755270 : Int) * 549755813888 = (16975377635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P02AtanRatio) = q11EdgeS000G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P02AtanH0 : Rat := ((993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G033082P02AtanH1 : Rat := ((821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G033082P02AtanH2 : Rat := ((135954639347113774119950338792702013516474950537739409534571992143521591877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G033082P02AtanH3 : Rat := ((16064605375935051498108828139450474643064341233175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G033082P02AtanH4 : Rat := ((13287810131710901140406687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P02AtanP1 : Rat := ((1152653783335531262361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G033082P02AtanP2 : Rat := ((1328610744237713846862925551347566215294321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G033082P02AtanP3 : Rat := ((1531428200925836757058501652910739795875202375949081630284351881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G033082P02AtanP4 : Rat := ((1765206509703891877935815038575370723772545408292703270541607426205760297016654851041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G033082P02AtanP5 : Rat := ((2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G033082P02AtanP6 : Rat := ((2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G033082P02AtanH6_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 6 0 = q11EdgeS000G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P02AtanH5_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 5 1 = q11EdgeS000G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1152653783335531262361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH6)) = q11EdgeS000G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 5 0 q11EdgeS000G033082P02AtanH6 q11EdgeS000G033082P02AtanH5 q11EdgeS000G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea54d85d5410b1a9 : q11EdgeS000G033082P02AtanH4 = N3.frac (13287810131710901140406687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanH4_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 4 2 = q11EdgeS000G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH4 = N3.frac (13287810131710901140406687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea54d85d5410b1a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1152653783335531262361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1152653783335531262361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH5) = N3.frac (-1152653783335531262361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1152653783335531262361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287810131710901140406687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH5)) = N3.frac (13287810131710901140406687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287810131710901140406687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287810131710901140406687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH5)) = q11EdgeS000G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 4 1 q11EdgeS000G033082P02AtanH5 q11EdgeS000G033082P02AtanH4 q11EdgeS000G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c913c87664e5149d : q11EdgeS000G033082P02AtanH3 = N3.frac (16064605375935051498108828139450474643064341233175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanH3_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 3 3 = q11EdgeS000G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH3 = N3.frac (16064605375935051498108828139450474643064341233175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c913c87664e5149d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH4 = N3.frac (13287810131710901140406687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea54d85d5410b1a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1152653783335531262361 : Int) * (13287810131710901140406687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1701804957840086018815002918376939021559534223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH4) = N3.frac (-1701804957840086018815002918376939021559534223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1701804957840086018815002918376939021559534223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064605375935051498108828139450474643064341233175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH4)) = N3.frac (16064605375935051498108828139450474643064341233175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064605375935051498108828139450474643064341233175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064605375935051498108828139450474643064341233175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH4)) = q11EdgeS000G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 3 2 q11EdgeS000G033082P02AtanH4 q11EdgeS000G033082P02AtanH3 q11EdgeS000G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_70ba8d323118937a : q11EdgeS000G033082P02AtanH2 = N3.frac (135954639347113774119950338792702013516474950537739409534571992143521591877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanH2_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 2 4 = q11EdgeS000G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH2 = N3.frac (135954639347113774119950338792702013516474950537739409534571992143521591877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ba8d323118937a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH3 = N3.frac (16064605375935051498108828139450474643064341233175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c913c87664e5149d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1152653783335531262361 : Int) * (16064605375935051498108828139450474643064341233175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18516928164363851592713752900542440448261904336650048158337071202026175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH3) = N3.frac (-18516928164363851592713752900542440448261904336650048158337071202026175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18516928164363851592713752900542440448261904336650048158337071202026175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135954639347113774119950338792702013516474950537739409534571992143521591877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH3)) = N3.frac (135954639347113774119950338792702013516474950537739409534571992143521591877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135954639347113774119950338792702013516474950537739409534571992143521591877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135954639347113774119950338792702013516474950537739409534571992143521591877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH3)) = q11EdgeS000G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 2 3 q11EdgeS000G033082P02AtanH3 q11EdgeS000G033082P02AtanH2 q11EdgeS000G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7887f87f33d45a47 : q11EdgeS000G033082P02AtanH1 = N3.frac (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanH1_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 1 5 = q11EdgeS000G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH1 = N3.frac (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7887f87f33d45a47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH2 = N3.frac (135954639347113774119950338792702013516474950537739409534571992143521591877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ba8d323118937a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1152653783335531262361 : Int) * (135954639347113774119950338792702013516474950537739409534571992143521591877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-156708629405468373634739819273897577681226919851352539492973415882470141814956494701550053441597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH2) = N3.frac (-156708629405468373634739819273897577681226919851352539492973415882470141814956494701550053441597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-156708629405468373634739819273897577681226919851352539492973415882470141814956494701550053441597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH2)) = N3.frac (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH2)) = q11EdgeS000G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 1 4 q11EdgeS000G033082P02AtanH2 q11EdgeS000G033082P02AtanH1 q11EdgeS000G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_386ca0ac0c4d7064 : q11EdgeS000G033082P02AtanH0 = N3.frac (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanH0_exact : hsum (-q11EdgeS000G033082P02AtanDown ^ 2) 0 6 = q11EdgeS000G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge8 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (-1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P02AtanH0 = N3.frac (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_386ca0ac0c4d7064
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P02AtanH1 = N3.frac (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7887f87f33d45a47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1152653783335531262361 : Int) * (821884882941333976601179137417455871388997560347757258811132098763907184000101742274735753310256969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-315782906596202949161503706293067010870288520158924937948064589119015794225458483590018676838766678335284844099289214603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH1) = N3.frac (-315782906596202949161503706293067010870288520158924937948064589119015794225458483590018676838766678335284844099289214603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-315782906596202949161503706293067010870288520158924937948064589119015794225458483590018676838766678335284844099289214603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH1)) = N3.frac (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P02AtanDown ^ 2)) * q11EdgeS000G033082P02AtanH1)) = q11EdgeS000G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P02AtanDown ^ 2) 0 5 q11EdgeS000G033082P02AtanH1 q11EdgeS000G033082P02AtanH0 q11EdgeS000G033082P02AtanH1_exact hBridge33
theorem q11EdgeS000G033082P02AtanP0_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5aa7bc2cbd30fb7d : q11EdgeS000G033082P02AtanP1 = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP1_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP1 = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5aa7bc2cbd30fb7d
  have hBridge2 : q11EdgeS000G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP0 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152653783335531262361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1152653783335531262361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP0 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 0 q11EdgeS000G033082P02AtanP0 q11EdgeS000G033082P02AtanP1 q11EdgeS000G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b7e4dab3a0be088 : q11EdgeS000G033082P02AtanP2 = N3.frac (1328610744237713846862925551347566215294321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP2_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP2 = N3.frac (1328610744237713846862925551347566215294321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b7e4dab3a0be088
  have hBridge2 : q11EdgeS000G033082P02AtanP1 = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5aa7bc2cbd30fb7d
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1152653783335531262361 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1328610744237713846862925551347566215294321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP1 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (1328610744237713846862925551347566215294321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1328610744237713846862925551347566215294321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1328610744237713846862925551347566215294321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP1 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 1 q11EdgeS000G033082P02AtanP1 q11EdgeS000G033082P02AtanP2 q11EdgeS000G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bdf4f2442e99029f : q11EdgeS000G033082P02AtanP3 = N3.frac (1531428200925836757058501652910739795875202375949081630284351881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP3_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP3 = N3.frac (1531428200925836757058501652910739795875202375949081630284351881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf4f2442e99029f
  have hBridge2 : q11EdgeS000G033082P02AtanP2 = N3.frac (1328610744237713846862925551347566215294321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b7e4dab3a0be088
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1328610744237713846862925551347566215294321 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1531428200925836757058501652910739795875202375949081630284351881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP2 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (1531428200925836757058501652910739795875202375949081630284351881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531428200925836757058501652910739795875202375949081630284351881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1531428200925836757058501652910739795875202375949081630284351881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP2 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 2 q11EdgeS000G033082P02AtanP2 q11EdgeS000G033082P02AtanP3 q11EdgeS000G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4d748e34ee0f1e47 : q11EdgeS000G033082P02AtanP4 = N3.frac (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP4_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP4 = N3.frac (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d748e34ee0f1e47
  have hBridge2 : q11EdgeS000G033082P02AtanP3 = N3.frac (1531428200925836757058501652910739795875202375949081630284351881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf4f2442e99029f
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531428200925836757058501652910739795875202375949081630284351881 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP3 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP3 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 3 q11EdgeS000G033082P02AtanP3 q11EdgeS000G033082P02AtanP4 q11EdgeS000G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9d8fece9cb48795 : q11EdgeS000G033082P02AtanP5 = N3.frac (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP5_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP5 = N3.frac (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d8fece9cb48795
  have hBridge2 : q11EdgeS000G033082P02AtanP4 = N3.frac (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d748e34ee0f1e47
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1765206509703891877935815038575370723772545408292703270541607426205760297016654851041 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP4 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP4 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 4 q11EdgeS000G033082P02AtanP4 q11EdgeS000G033082P02AtanP5 q11EdgeS000G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1334cd6ed2fc7c2a : q11EdgeS000G033082P02AtanP6 = N3.frac (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanP6_exact : (q11EdgeS000G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P02AtanP6 = N3.frac (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1334cd6ed2fc7c2a
  have hBridge2 : q11EdgeS000G033082P02AtanP5 = N3.frac (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d8fece9cb48795
  have hBridge3 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33950755269 : Int) * (33950755269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1152653783335531262361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P02AtanDown ^ 2) = (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanDown) := pow_two q11EdgeS000G033082P02AtanDown
  have hBridge10 : (q11EdgeS000G033082P02AtanDown ^ 2) = N3.frac (1152653783335531262361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2034671961778699151454493073520650938210474546398828389164901144866981786636361733045482642514221144967801 : Int) * (1152653783335531262361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P02AtanP5 * (q11EdgeS000G033082P02AtanDown ^ 2)) = N3.frac (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P02AtanP5 * (q11EdgeS000G033082P02AtanDown ^ 2)) = q11EdgeS000G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P02AtanDown ^ 2) 5 q11EdgeS000G033082P02AtanP5 q11EdgeS000G033082P02AtanP6 q11EdgeS000G033082P02AtanP5_exact hBridge19
def q11EdgeS000G033082P02AtanSeries : QI := ⟨((530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Rat) / (5005 * 2 ^ 520)), ((530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G033082P02AtanShifted : QI := ⟨((530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Rat) / (5005 * 2 ^ 520)), ((530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G033082P02AtanPositive : QI := ⟨((504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Rat) / (95462799072265625 * 2 ^ 520)), ((504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G033082P02AtanValue : QI := ⟨((211646106861 : Rat) / 137438953472), ((846584427445 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3da41c1e8fef1d70 : q11EdgeS000G033082P02AtanSeries.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e1f12ca71d2c49e : q11EdgeS000G033082P02AtanSeries.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanSeries_exact : atser q11EdgeS000G033082P02AtanRatio = q11EdgeS000G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P02AtanRatio q11EdgeS000G033082P02AtanDown q11EdgeS000G033082P02AtanUp q11EdgeS000G033082P02AtanH0 q11EdgeS000G033082P02AtanP6 q11EdgeS000G033082P02AtanSeries
    q11EdgeS000G033082P02AtanDown_exact q11EdgeS000G033082P02AtanUp_exact q11EdgeS000G033082P02AtanH0_exact q11EdgeS000G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02AtanDown = N3.frac (33950755269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P02AtanUp = N3.frac (16975377635) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G033082P02AtanH0 = N3.frac (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_386ca0ac0c4d7064
  have hBridge7 : q11EdgeS000G033082P02AtanP6 = N3.frac (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1334cd6ed2fc7c2a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33950755269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33950755269 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33950755269 : Int) * (993850420156863604068367377514866504606066441719092127501855787679030318682258401448823442336014298424487436365408495735157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (33741972388738500812338453578390566107086023015558548465680050190821983872812433559808159718740155110694505228807194695917745546292233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) = N3.frac (33741972388738500812338453578390566107086023015558548465680050190821983872812433559808159718740155110694505228807194695917745546292233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33950755269 : Int) * (2345272334590945037569050662748841022754517528032018104404777271439861043889493731249405291307838114117037943506948052228238161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) = N3.frac (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat)) = N3.frac (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((33741972388738500812338453578390566107086023015558548465680050190821983872812433559808159718740155110694505228807194695917745546292233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) - ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat))) = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((33741972388738500812338453578390566107086023015558548465680050190821983872812433559808159718740155110694505228807194695917745546292233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (79623767070853458193936849739648156376926284858385893858823884057108305552459069549958216646986064753858049243191440922297143935157620309 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (530290041131108428507940739937503686884846594127279909202380593920940631450752450213195963187992017969683459612219569238761213417707237564688540948987760922069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) + ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat))) = N3.frac (530290041131108428507940739937503686884846594127279909202380593920940631450752450213195963187992017969683459612219569238761213417707237564688540948987760922069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16975377635 : Int) * 1099511627776 - (33950755269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G033082P02AtanUp - q11EdgeS000G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((530290041131108428507940739937503686884846594127279909202380593920940631450752450213195963187992017969683459612219569238761213417707237564688540948987760922069 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) + ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P02AtanUp - q11EdgeS000G033082P02AtanDown)) = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P02AtanSeries.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da41c1e8fef1d70
  have hBridge52 : q11EdgeS000G033082P02AtanSeries.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e1f12ca71d2c49e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) - ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat))) = q11EdgeS000G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanH0) + ((q11EdgeS000G033082P02AtanDown * q11EdgeS000G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P02AtanUp - q11EdgeS000G033082P02AtanDown)) = q11EdgeS000G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b52d80df43a0c46 : q11EdgeS000G033082P02AtanShifted.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7ea09c367c09ca6 : q11EdgeS000G033082P02AtanShifted.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanShifted_exact : atanS q11EdgeS000G033082P02AtanReduced = q11EdgeS000G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P02AtanReduced q11EdgeS000G033082P02AtanRatio q11EdgeS000G033082P02AtanIndex q11EdgeS000G033082P02AtanSeries q11EdgeS000G033082P02AtanShifted
    q11EdgeS000G033082P02AtanIndex_exact q11EdgeS000G033082P02AtanRatio_exact q11EdgeS000G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02AtanSeries.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da41c1e8fef1d70
  have hBridge5 : q11EdgeS000G033082P02AtanSeries.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e1f12ca71d2c49e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P02AtanSeries.lo) = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P02AtanSeries.hi) = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P02AtanShifted.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b52d80df43a0c46
  have hBridge17 : q11EdgeS000G033082P02AtanShifted.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7ea09c367c09ca6
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P02AtanSeries.lo) = q11EdgeS000G033082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P02AtanSeries.hi) = q11EdgeS000G033082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e991f1039e1eb5fb : q11EdgeS000G033082P02AtanPositive.lo = N3.frac (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbdee34d67e70408 : q11EdgeS000G033082P02AtanPositive.hi = N3.frac (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P02AtanPositive_exact : atanP q11EdgeS000G033082P02AtanMagnitude = q11EdgeS000G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P02AtanMagnitude q11EdgeS000G033082P02AtanReduced q11EdgeS000G033082P02AtanShifted q11EdgeS000G033082P02AtanPositive
    q11EdgeS000G033082P02AtanReduced_exact q11EdgeS000G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02AtanMagnitude = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (2382463193687185703861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2308897418862185703860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P02AtanShifted.lo = N3.frac (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b52d80df43a0c46
  have hBridge24 : q11EdgeS000G033082P02AtanShifted.hi = N3.frac (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7ea09c367c09ca6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (530290041146732780002272281055568581019961391487551642906418774530990712033677435765988890116694150015516236927874503029023853565298954682963378816945743252949 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P02AtanShifted.hi) = N3.frac (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (530290041131108428446630439292946524075515219827750828792147354579983493179458059489222567912598534416215632794040299378290515500449828054519740118916393284139 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P02AtanShifted.lo) = N3.frac (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P02AtanPositive.lo = N3.frac (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e991f1039e1eb5fb
  have hBridge46 : q11EdgeS000G033082P02AtanPositive.hi = N3.frac (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbdee34d67e70408
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P02AtanShifted.hi) = q11EdgeS000G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P02AtanShifted.lo) = q11EdgeS000G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P02AtanValue_exact : atanI q11EdgeS000G033082P02AtanArgument = q11EdgeS000G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P02AtanArgument q11EdgeS000G033082P02AtanMagnitude q11EdgeS000G033082P02AtanPositive q11EdgeS000G033082P02AtanValue
    q11EdgeS000G033082P02AtanMagnitude_exact q11EdgeS000G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02AtanArgument = N3.frac (2382463193687185703861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (2382463193687185703861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382463193687185703861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P02AtanPositive.lo = N3.frac (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e991f1039e1eb5fb
  have hBridge10 : q11EdgeS000G033082P02AtanPositive.hi = N3.frac (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbdee34d67e70408
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1693168854888 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179006806838946027969436386302030804563414373274232133209156056656901760364573893321096331998677574099629208979825105821824231526071132859876141467755247608901416527748661248 rfl
  have hInt13 : (504582697449369102623013189082306254269393744785789645380400813291235490676796553461209012966374976782449701653850083957209672750285148248861783427577484443294625667848687423 : Int) * 1099511627776 < ((1693168854888 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148659593011457773218883902350411870573471495534678652218121409289521232655534029622719004243145432031174548101343657286198415854171994984762044143941289991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P02AtanPositive.lo) = N3.frac (1693168854888) 1099511627776 := root129_rdn_cert (1693168854888 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1693168854890 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179006809926081307477875648978519525790941609970473442880912920949660032593976199107780023485643064289610029646911889225208106624098932572354346909436010687319828135344603135 rfl
  have hInt17 : (504582697449667113480433874325626839730116805496855066422754543095161011150072073791825495344120772737182293886317938528931450821901035525790363283932690064527895026082951361 : Int) * 1099511627776 ≤ (1693168854890 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148659589924322493710444639673923149345944258838437342546364544996762960426131723836035312756179941841193727434256873882814540756144195272283838702260526912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G033082P02AtanPositive.hi) = N3.frac (1693168854890) 1099511627776 := root129_rup_cert (1693168854890 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P02AtanValue.lo = N3.frac (211646106861) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G033082P02AtanValue.hi = N3.frac (846584427445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693168854888 : Int) * 137438953472 = (211646106861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P02AtanPositive.lo) = q11EdgeS000G033082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693168854890 : Int) * 549755813888 = (846584427445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P02AtanPositive.hi) = q11EdgeS000G033082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P02 : EV := ⟨⟨((-644281317189 : Rat) / 1099511627776), ((-322140658593 : Rat) / 549755813888)⟩, ⟨((708973445483 : Rat) / 1099511627776), ((177243361371 : Rat) / 274877906944)⟩, ⟨((211646106861 : Rat) / 137438953472), ((846584427445 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082P02AtU_exact : edge q11EdgeS000G033082P02U q11EdgeS000G033082Y = q11EdgeS000G033082P02 := by
  refine q11Edge082_exact q11EdgeS000G033082P02U q11EdgeS000G033082Y q11EdgeS000G033082P02LogArgument q11EdgeS000G033082P02AtanArgument q11EdgeS000G033082P02LogValue q11EdgeS000G033082P02AtanValue q11EdgeS000G033082P02
    q11EdgeS000G033082P02LogArgument_exact q11EdgeS000G033082P02AtanArgument_exact q11EdgeS000G033082P02LogValue_exact q11EdgeS000G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P02U = N3.frac (2382463193687185703861) (1250825601834534445000) := rfl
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
  have hInt17 : 0 < (1250825601834534445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250825601834534444999 rfl
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (2382463193687185703861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382463193687185703861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P02LogValue.lo = N3.frac (708973445483) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082P02LogValue.hi = N3.frac (177243361371) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (708973445483 : Int) * (1099511627776 : Int) = (708973445483 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) = N3.frac (708973445483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (177243361371 : Int) * (274877906944 : Int) = (177243361371 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) = N3.frac (177243361371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P02AtanValue.lo = N3.frac (211646106861) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G033082P02AtanValue.hi = N3.frac (846584427445) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((708973445483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390538182293 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390538182293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382463193687185703861 : Int) * (-390538182293 : Int) * (1375297293536983819433090744320000 : Int) = (-930442845042569097232610731933273 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (-930442845042569097232610731933273) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (211646106861 : Int) * (537225505287884304466051072 : Int) = (48655968249763167419765625 : Int) * 250165120366906889 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.lo) = N3.frac (48655968249763167419765625) (537225505287884304466051072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-930442845042569097232610731933273 : Int) * 537225505287884304466051072 + (48655968249763167419765625 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (-805883566323175388638010731933273 : Int) * 1375297293536983819433090744320000 * 537225505287884304466051072 := rfl
  have hBridge57 : ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.lo)) = N3.frac (-805883566323175388638010731933273) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((177243361371 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97634545573 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-97634545573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382463193687185703861 : Int) * (-97634545573 : Int) * (343824323384245954858272686080000 : Int) = (-232610711260046658509730886557353 : Int) * 1250825601834534445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (-232610711260046658509730886557353) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (846584427445 : Int) * (2148902021151537217864204288 : Int) = (194623872999282562725390625 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.hi) = N3.frac (194623872999282562725390625) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-232610711260046658509730886557353 : Int) * 2148902021151537217864204288 + (194623872999282562725390625 : Int) * 343824323384245954858272686080000) * (343824323384245954858272686080000 : Int) = (-201470891580161448473668386557353 : Int) * 343824323384245954858272686080000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.hi)) = N3.frac (-201470891580161448473668386557353) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-644281317189 : Int) * 1375297293536983819433090744320000 ≤ (-805883566323175388638010731933273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552085036011244509343840471089152 rfl
  have hInt80 : (-805883566323175388638010731933273 : Int) * 1099511627776 < ((-644281317189 : Int)+1) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823212257525739310089250273230847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.lo))) = N3.frac (-644281317189) 1099511627776 := root129_rdn_cert (-644281317189 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343824323384245954858272686080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-644281317186 : Int)-1) * 343824323384245954858272686080000 < (-201470891580161448473668386557353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145702320699389713540165845123071 rfl
  have hInt84 : (-201470891580161448473668386557353 : Int) * 1099511627776 ≤ (-644281317186 : Int) * 343824323384245954858272686080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198122002684856241318106840956928 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.hi))) = N3.frac (-644281317186) 1099511627776 := root129_rup_cert (-644281317186 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P02.g.lo = N3.frac (-644281317189) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-644281317189 : Int) * 1099511627776 = (-644281317189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.lo))) = q11EdgeS000G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P02.g.hi = N3.frac (-322140658593) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-644281317186 : Int) * 549755813888 = (-322140658593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P02AtanValue.hi))) = q11EdgeS000G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P02.l.lo = N3.frac (708973445483) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708973445483 : Int) * 1099511627776 = (708973445483 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.lo) = q11EdgeS000G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P02.l.hi = N3.frac (177243361371) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (177243361371 : Int) * 274877906944 = (177243361371 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P02LogValue.hi) = q11EdgeS000G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P02.a.lo = N3.frac (211646106861) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211646106861 : Int) * 137438953472 = (211646106861 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G033082P02AtanValue.lo = q11EdgeS000G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P02.a.hi = N3.frac (846584427445) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846584427445 : Int) * 549755813888 = (846584427445 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082P02AtanValue.hi = q11EdgeS000G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P02_exact : edge (q11EdgeS000G033082X - pinnedEdge 2) q11EdgeS000G033082Y = q11EdgeS000G033082P02 := by
  rw [q11EdgeS000G033082P02U_exact]
  exact q11EdgeS000G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
