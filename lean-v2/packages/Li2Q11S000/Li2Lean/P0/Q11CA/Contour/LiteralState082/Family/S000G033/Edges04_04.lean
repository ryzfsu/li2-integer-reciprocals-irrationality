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
def q11EdgeS000G033082P04U : Rat := ((2069756793228552092611 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082P04LogArgument : Rat := ((4289305106341341945304825772082867120797321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082P04AtanArgument : Rat := ((2069756793228552092611 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082P04U_exact : q11EdgeS000G033082X - pinnedEdge 4 = q11EdgeS000G033082P04U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (24 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (2069756793228552092611 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 4) = N3.frac (2069756793228552092611) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P04U = N3.frac (2069756793228552092611) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069756793228552092611 : Int) * 1250825601834534445000 = (2069756793228552092611 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 4) = q11EdgeS000G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P04LogArgument_exact : q11EdgeS000G033082P04U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P04LogArgument := by
  have hBridge1 : q11EdgeS000G033082P04U = N3.frac (2069756793228552092611) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069756793228552092611 : Int) * (2069756793228552092611 : Int) * (1564564686204725299141100629891458025000000 : Int) = (4283893183115739341524200772082867120797321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082P04U * q11EdgeS000G033082P04U) = N3.frac (4283893183115739341524200772082867120797321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04U ^ 2) = (q11EdgeS000G033082P04U * q11EdgeS000G033082P04U) := pow_two q11EdgeS000G033082P04U
  have hBridge8 : (q11EdgeS000G033082P04U ^ 2) = N3.frac (4283893183115739341524200772082867120797321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4283893183115739341524200772082867120797321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P04U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P04LogArgument = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 = (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P04U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P04AtanArgument_exact : q11EdgeS000G033082P04U / q11EdgeS000G033082Y = q11EdgeS000G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P04U = N3.frac (2069756793228552092611) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069756793228552092611 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (2069756793228552092611 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P04U / q11EdgeS000G033082Y) = N3.frac (2069756793228552092611) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P04AtanArgument = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2069756793228552092611 : Int) * 73565774825000000000 = (2069756793228552092611 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P04U / q11EdgeS000G033082Y) = q11EdgeS000G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P04LogK : Int := 2
def q11EdgeS000G033082P04LogDown : Rat := ((753586745419 : Rat) / 1099511627776)
def q11EdgeS000G033082P04LogUp : Rat := ((188396686355 : Rat) / 274877906944)
def q11EdgeS000G033082P04LogY : Rat := ((-345924882357 : Rat) / 1853098373195)
theorem q11EdgeS000G033082P04LogK_exact : logRed q11EdgeS000G033082P04LogArgument = q11EdgeS000G033082P04LogK := by
  have hBridge1 : q11EdgeS000G033082P04LogArgument = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (39889780504944322320126611323109707777081 : Int) * 4289305106341341945304825772082867120797321 + (-109359134025797904159985532496312347123650 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P04LogArgument.num = (4289305106341341945304825772082867120797321 : Int) ∧ q11EdgeS000G033082P04LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (39889780504944322320126611323109707777081) (-109359134025797904159985532496312347123650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4289305106341341945304825772082867120797321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4289305106341341945304825772082867120797321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4289305106341341945304825772082867120797321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4289305106341341945304825772082867120797321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P04LogArgument / pow2z (1 : Int)) = N3.frac (4289305106341341945304825772082867120797321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3129129372409450598282201259782916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129129372409450598282201259782916049999999 rfl
  have hInt41 : (4 : Int) * 3129129372409450598282201259782916050000000 < (4289305106341341945304825772082867120797321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351397829386223442785672277116937162391962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4289305106341341945304825772082867120797321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G033082P04LogDown_exact : rdn (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK) = q11EdgeS000G033082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogArgument = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289305106341341945304825772082867120797321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK) = N3.frac (4289305106341341945304825772082867120797321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753586745419 : Int) * 6258258744818901196564402519565832100000000 ≤ (4289305106341341945304825772082867120797321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3205880891642466221010324795374685789988096 rfl
  have hInt18 : (4289305106341341945304825772082867120797321 : Int) * 1099511627776 < ((753586745419 : Int)+1) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3052377853176434975554077724191146310011903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK)) = N3.frac (753586745419) 1099511627776 := root129_rdn_cert (753586745419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P04LogDown = N3.frac (753586745419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753586745419 : Int) * 1099511627776 = (753586745419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK)) = q11EdgeS000G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P04LogUp_exact : rup (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK) = q11EdgeS000G033082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogArgument = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4289305106341341945304825772082867120797321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (4289305106341341945304825772082867120797321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK) = N3.frac (4289305106341341945304825772082867120797321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753586745420 : Int)-1) * 6258258744818901196564402519565832100000000 < (4289305106341341945304825772082867120797321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3205880891642466221010324795374685789988095 rfl
  have hInt18 : (4289305106341341945304825772082867120797321 : Int) * 1099511627776 ≤ (753586745420 : Int) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3052377853176434975554077724191146310011904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK)) = N3.frac (753586745420) 1099511627776 := root129_rup_cert (753586745420 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P04LogUp = N3.frac (188396686355) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753586745420 : Int) * 274877906944 = (188396686355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P04LogArgument / pow2z q11EdgeS000G033082P04LogK)) = q11EdgeS000G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P04LogY_exact : logCoordinate q11EdgeS000G033082P04LogDown = q11EdgeS000G033082P04LogY := by
  have hBridge1 : q11EdgeS000G033082P04LogDown = N3.frac (753586745419) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753586745419 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345924882357 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P04LogDown - (1 : Rat)) = N3.frac (-345924882357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753586745419 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853098373195 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P04LogDown + (1 : Rat)) = N3.frac (1853098373195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345924882357 : Int) * 1099511627776 * (1853098373195 : Int) = (-345924882357 : Int) * 1099511627776 * (1853098373195 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P04LogDown - (1 : Rat)) / (q11EdgeS000G033082P04LogDown + (1 : Rat))) = N3.frac (-345924882357) (1853098373195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P04LogDown = ((q11EdgeS000G033082P04LogDown - (1 : Rat)) / (q11EdgeS000G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P04LogDown = N3.frac (-345924882357) (1853098373195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt23 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345924882357 : Int) * 1853098373195 = (-345924882357 : Int) * 1853098373195 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P04LogDown = q11EdgeS000G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P04LogH0 : Rat := ((37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068 : Rat) / 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125)
def q11EdgeS000G033082P04LogH1 : Rat := ((10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621 : Rat) / 32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375)
def q11EdgeS000G033082P04LogH2 : Rat := ((639562628704450268385735287371769534842527954442863096861199084317535564768 : Rat) / 3118039222387372861794009874729617350254428952114136183126974937863193703125)
def q11EdgeS000G033082P04LogH3 : Rat := ((133329831828285687269640605177855954756310229104007 : Rat) / 907997440596881692230817044003185946127132783848125)
def q11EdgeS000G033082P04LogH4 : Rat := ((38850685606220849048467316 : Rat) / 339963384493057593956294475)
def q11EdgeS000G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P04LogP1 : Rat := ((119664024233704289875449 : Rat) / 3433973580737955494508025)
def q11EdgeS000G033082P04LogP2 : Rat := ((14319478695804567559735067399739893967932951601 : Rat) / 11792174553206255743257364207833583715936789400625)
def q11EdgeS000G033082P04LogP3 : Rat := ((1713526445668770071767385588227854086161979675518952111916051235143849 : Rat) / 40494015875160686516805323048436588964343233144339430949700973219002515625)
def q11EdgeS000G033082P04LogP4 : Rat := ((205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201 : Rat) / 139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625)
def q11EdgeS000G033082P04LogP5 : Rat := ((24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249 : Rat) / 477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625)
def q11EdgeS000G033082P04LogP6 : Rat := ((2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801 : Rat) / 1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625)
theorem q11EdgeS000G033082P04LogH6_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 6 0 = q11EdgeS000G033082P04LogH6 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P04LogH5_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 5 1 = q11EdgeS000G033082P04LogH5 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433973580737955494508025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH6)) = q11EdgeS000G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 5 0 q11EdgeS000G033082P04LogH6 q11EdgeS000G033082P04LogH5 q11EdgeS000G033082P04LogH6_exact hBridge32
theorem q11EdgeS000G033082P04LogH4_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 4 2 = q11EdgeS000G033082P04LogH4 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH4 = N3.frac (38850685606220849048467316) (339963384493057593956294475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37773709388117510439588275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (1 : Int) * (37773709388117510439588275 : Int) = (119664024233704289875449 : Int) * 3433973580737955494508025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH5) = N3.frac (119664024233704289875449) (37773709388117510439588275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37773709388117510439588275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339963384493057593956294475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37773709388117510439588275 + (119664024233704289875449 : Int) * 9) * (339963384493057593956294475 : Int) = (38850685606220849048467316 : Int) * 9 * 37773709388117510439588275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH5)) = N3.frac (38850685606220849048467316) (339963384493057593956294475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339963384493057593956294475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339963384493057593956294475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38850685606220849048467316 : Int) * 339963384493057593956294475 = (38850685606220849048467316 : Int) * 339963384493057593956294475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH5)) = q11EdgeS000G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 4 1 q11EdgeS000G033082P04LogH5 q11EdgeS000G033082P04LogH4 q11EdgeS000G033082P04LogH5_exact hBridge32
theorem q11EdgeS000G033082P04LogH3_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 3 3 = q11EdgeS000G033082P04LogH3 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH3 = N3.frac (133329831828285687269640605177855954756310229104007) (907997440596881692230817044003185946127132783848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH4 = N3.frac (38850685606220849048467316) (339963384493057593956294475) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339963384493057593956294475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129713920085268813175831006286169420875304683406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (38850685606220849048467316 : Int) * (129713920085268813175831006286169420875304683406875 : Int) = (516558820430982013401371270240933411572220813876 : Int) * 3433973580737955494508025 * 339963384493057593956294475 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH4) = N3.frac (516558820430982013401371270240933411572220813876) (129713920085268813175831006286169420875304683406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129713920085268813175831006286169420875304683406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907997440596881692230817044003185946127132783848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129713920085268813175831006286169420875304683406875 + (516558820430982013401371270240933411572220813876 : Int) * 7) * (907997440596881692230817044003185946127132783848125 : Int) = (133329831828285687269640605177855954756310229104007 : Int) * 7 * 129713920085268813175831006286169420875304683406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH4)) = N3.frac (133329831828285687269640605177855954756310229104007) (907997440596881692230817044003185946127132783848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907997440596881692230817044003185946127132783848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907997440596881692230817044003185946127132783848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133329831828285687269640605177855954756310229104007 : Int) * 907997440596881692230817044003185946127132783848125 = (133329831828285687269640605177855954756310229104007 : Int) * 907997440596881692230817044003185946127132783848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH4)) = q11EdgeS000G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 3 2 q11EdgeS000G033082P04LogH4 q11EdgeS000G033082P04LogH3 q11EdgeS000G033082P04LogH4_exact hBridge32
theorem q11EdgeS000G033082P04LogH2_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 2 4 = q11EdgeS000G033082P04LogH2 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH2 = N3.frac (639562628704450268385735287371769534842527954442863096861199084317535564768) (3118039222387372861794009874729617350254428952114136183126974937863193703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH3 = N3.frac (133329831828285687269640605177855954756310229104007) (907997440596881692230817044003185946127132783848125) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907997440596881692230817044003185946127132783848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (133329831828285687269640605177855954756310229104007 : Int) * (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) = (15954784226975696026933312425846064791642164020035860235804096744896824143 : Int) * 3433973580737955494508025 * 907997440596881692230817044003185946127132783848125 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH3) = N3.frac (15954784226975696026933312425846064791642164020035860235804096744896824143) (3118039222387372861794009874729617350254428952114136183126974937863193703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3118039222387372861794009874729617350254428952114136183126974937863193703125 + (15954784226975696026933312425846064791642164020035860235804096744896824143 : Int) * 5) * (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) = (639562628704450268385735287371769534842527954442863096861199084317535564768 : Int) * 5 * 3118039222387372861794009874729617350254428952114136183126974937863193703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH3)) = N3.frac (639562628704450268385735287371769534842527954442863096861199084317535564768) (3118039222387372861794009874729617350254428952114136183126974937863193703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639562628704450268385735287371769534842527954442863096861199084317535564768 : Int) * 3118039222387372861794009874729617350254428952114136183126974937863193703125 = (639562628704450268385735287371769534842527954442863096861199084317535564768 : Int) * 3118039222387372861794009874729617350254428952114136183126974937863193703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH3)) = q11EdgeS000G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 2 3 q11EdgeS000G033082P04LogH3 q11EdgeS000G033082P04LogH2 q11EdgeS000G033082P04LogH3_exact hBridge32
theorem q11EdgeS000G033082P04LogH1_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 1 5 = q11EdgeS000G033082P04LogH1 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH1 = N3.frac (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621) (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH2 = N3.frac (639562628704450268385735287371769534842527954442863096861199084317535564768) (3118039222387372861794009874729617350254428952114136183126974937863193703125) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3118039222387372861794009874729617350254428952114136183126974937863193703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (639562628704450268385735287371769534842527954442863096861199084317535564768 : Int) * (10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125 : Int) = (76532637900260955795166073531332052625318750767683666315562818259886318415172082995021082592580832 : Int) * 3433973580737955494508025 * 3118039222387372861794009874729617350254428952114136183126974937863193703125 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH2) = N3.frac (76532637900260955795166073531332052625318750767683666315562818259886318415172082995021082592580832) (10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125 + (76532637900260955795166073531332052625318750767683666315562818259886318415172082995021082592580832 : Int) * 3) * (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 : Int) = (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621 : Int) * 3 * 10707264313382957109261912787621353005743190054294520794788369701744874120383147293915247699780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH2)) = N3.frac (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621) (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621 : Int) * 32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 = (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621 : Int) * 32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH2)) = q11EdgeS000G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 1 4 q11EdgeS000G033082P04LogH2 q11EdgeS000G033082P04LogH1 q11EdgeS000G033082P04LogH2_exact hBridge32
theorem q11EdgeS000G033082P04LogH0_exact : hsum (q11EdgeS000G033082P04LogY ^ 2) 0 6 = q11EdgeS000G033082P04LogH0 := by
  have hBridge1 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt2 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge6 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge8 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P04LogH0 = N3.frac (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068) (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P04LogH1 = N3.frac (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621) (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375) := rfl
  have hInt19 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119664024233704289875449 : Int) * (10936862227083739976647411008215349163619146306597571793735058156524533075628663542900310947557820621 : Int) * (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) = (436249648860811243607174108322146203888480701797893217926271529676530510882867283617857945558599275341829992449629991277943 : Int) * 3433973580737955494508025 * 32121792940148871327785738362864059017229570162883562384365109105234622361149441881745743099340234375 := rfl
  have hBridge23 : ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH1) = N3.frac (436249648860811243607174108322146203888480701797893217926271529676530510882867283617857945558599275341829992449629991277943) (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 + (436249648860811243607174108322146203888480701797893217926271529676530510882867283617857945558599275341829992449629991277943 : Int) * 1) * (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) = (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068 : Int) * 1 * 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH1)) = N3.frac (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068) (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068 : Int) * 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 = (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068 : Int) * 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P04LogY ^ 2) * q11EdgeS000G033082P04LogH1)) = q11EdgeS000G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 0 5 q11EdgeS000G033082P04LogH1 q11EdgeS000G033082P04LogH0 q11EdgeS000G033082P04LogH1_exact hBridge32
theorem q11EdgeS000G033082P04LogP0_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P04LogP0 := by
  have hBridge1 : q11EdgeS000G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P04LogP1_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P04LogP1 := by
  have hBridge1 : q11EdgeS000G033082P04LogP1 = N3.frac (119664024233704289875449) (3433973580737955494508025) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119664024233704289875449 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP0 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119664024233704289875449 : Int) * 3433973580737955494508025 = (119664024233704289875449 : Int) * 3433973580737955494508025 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP0 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 0 q11EdgeS000G033082P04LogP0 q11EdgeS000G033082P04LogP1 q11EdgeS000G033082P04LogP0_exact hBridge19
theorem q11EdgeS000G033082P04LogP2_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P04LogP2 := by
  have hBridge1 : q11EdgeS000G033082P04LogP2 = N3.frac (14319478695804567559735067399739893967932951601) (11792174553206255743257364207833583715936789400625) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP1 = N3.frac (119664024233704289875449) (3433973580737955494508025) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11792174553206255743257364207833583715936789400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119664024233704289875449 : Int) * (119664024233704289875449 : Int) * (11792174553206255743257364207833583715936789400625 : Int) = (14319478695804567559735067399739893967932951601 : Int) * 3433973580737955494508025 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP1 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (14319478695804567559735067399739893967932951601) (11792174553206255743257364207833583715936789400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11792174553206255743257364207833583715936789400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11792174553206255743257364207833583715936789400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14319478695804567559735067399739893967932951601 : Int) * 11792174553206255743257364207833583715936789400625 = (14319478695804567559735067399739893967932951601 : Int) * 11792174553206255743257364207833583715936789400625 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP1 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 1 q11EdgeS000G033082P04LogP1 q11EdgeS000G033082P04LogP2 q11EdgeS000G033082P04LogP1_exact hBridge19
theorem q11EdgeS000G033082P04LogP3_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P04LogP3 := by
  have hBridge1 : q11EdgeS000G033082P04LogP3 = N3.frac (1713526445668770071767385588227854086161979675518952111916051235143849) (40494015875160686516805323048436588964343233144339430949700973219002515625) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP2 = N3.frac (14319478695804567559735067399739893967932951601) (11792174553206255743257364207833583715936789400625) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (11792174553206255743257364207833583715936789400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40494015875160686516805323048436588964343233144339430949700973219002515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14319478695804567559735067399739893967932951601 : Int) * (119664024233704289875449 : Int) * (40494015875160686516805323048436588964343233144339430949700973219002515625 : Int) = (1713526445668770071767385588227854086161979675518952111916051235143849 : Int) * 11792174553206255743257364207833583715936789400625 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP2 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (1713526445668770071767385588227854086161979675518952111916051235143849) (40494015875160686516805323048436588964343233144339430949700973219002515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40494015875160686516805323048436588964343233144339430949700973219002515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40494015875160686516805323048436588964343233144339430949700973219002515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1713526445668770071767385588227854086161979675518952111916051235143849 : Int) * 40494015875160686516805323048436588964343233144339430949700973219002515625 = (1713526445668770071767385588227854086161979675518952111916051235143849 : Int) * 40494015875160686516805323048436588964343233144339430949700973219002515625 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP2 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 2 q11EdgeS000G033082P04LogP2 q11EdgeS000G033082P04LogP3 q11EdgeS000G033082P04LogP2_exact hBridge19
theorem q11EdgeS000G033082P04LogP4_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P04LogP4 := by
  have hBridge1 : q11EdgeS000G033082P04LogP4 = N3.frac (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201) (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP3 = N3.frac (1713526445668770071767385588227854086161979675518952111916051235143849) (40494015875160686516805323048436588964343233144339430949700973219002515625) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (40494015875160686516805323048436588964343233144339430949700973219002515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1713526445668770071767385588227854086161979675518952111916051235143849 : Int) * (119664024233704289875449 : Int) * (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 : Int) = (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201 : Int) * 40494015875160686516805323048436588964343233144339430949700973219002515625 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP3 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201) (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201 : Int) * 139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 = (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201 : Int) * 139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP3 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 3 q11EdgeS000G033082P04LogP3 q11EdgeS000G033082P04LogP4 q11EdgeS000G033082P04LogP3_exact hBridge19
theorem q11EdgeS000G033082P04LogP5_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P04LogP5 := by
  have hBridge1 : q11EdgeS000G033082P04LogP5 = N3.frac (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249) (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP4 = N3.frac (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201) (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205047470119600879086276203908106961679308558809528928751199395281263479210036181023808463201 : Int) * (119664024233704289875449 : Int) * (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 : Int) = (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249 : Int) * 139055380693285157263141724514563026048612857847980789542706100022660702862118796024873346750390625 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP4 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249) (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249 : Int) * 477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 = (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249 : Int) * 477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP4 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 4 q11EdgeS000G033082P04LogP4 q11EdgeS000G033082P04LogP5 q11EdgeS000G033082P04LogP4_exact hBridge19
theorem q11EdgeS000G033082P04LogP6_exact : (q11EdgeS000G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P04LogP6 := by
  have hBridge1 : q11EdgeS000G033082P04LogP6 = N3.frac (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801) (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625) := rfl
  have hBridge2 : q11EdgeS000G033082P04LogP5 = N3.frac (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249) (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625) := rfl
  have hBridge3 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hInt4 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge8 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge10 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge9.trans hBridge8
  have hInt11 : (477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24536805433451675860459924814456225144124434935150265402162457685696603444259666436935979473278994429684464389852249 : Int) * (119664024233704289875449 : Int) * (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 : Int) = (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801 : Int) * 477512503560199995671288710266343388020552192176611538473498016740372409679215585009838389165768809168841590347710947265625 * 3433973580737955494508025 := rfl
  have hBridge15 : (q11EdgeS000G033082P04LogP5 * (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801) (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801 : Int) * 1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 = (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801 : Int) * 1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 := rfl
  have hBridge19 : (q11EdgeS000G033082P04LogP5 * (q11EdgeS000G033082P04LogY ^ 2)) = q11EdgeS000G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04LogY ^ 2) 5 q11EdgeS000G033082P04LogP5 q11EdgeS000G033082P04LogP6 q11EdgeS000G033082P04LogP5_exact hBridge19
def q11EdgeS000G033082P04LogPositive : QI := ⟨((277219072255 : Rat) / 274877906944), ((554438145273 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P04LogPositive_exact : logPos q11EdgeS000G033082P04LogArgument q11EdgeS000G033082P04LogK = q11EdgeS000G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P04LogArgument q11EdgeS000G033082P04LogK q11EdgeS000G033082P04LogDown q11EdgeS000G033082P04LogUp q11EdgeS000G033082P04LogY q11EdgeS000G033082P04LogH0 q11EdgeS000G033082P04LogP6 q11EdgeS000G033082P04LogPositive
    q11EdgeS000G033082P04LogDown_exact q11EdgeS000G033082P04LogUp_exact q11EdgeS000G033082P04LogY_exact q11EdgeS000G033082P04LogH0_exact q11EdgeS000G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04LogDown = N3.frac (753586745419) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P04LogUp = N3.frac (188396686355) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G033082P04LogY = N3.frac (-345924882357) (1853098373195) := rfl
  have hBridge7 : q11EdgeS000G033082P04LogH0 = N3.frac (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068) (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125) := rfl
  have hBridge8 : q11EdgeS000G033082P04LogP6 = N3.frac (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801) (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753586745419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753586745418 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853098373195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853098373194 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345924882357 : Int) * 1 < (0 : Int) * 1853098373195 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345924882356 rfl
  have hBridge16 : q11EdgeS000G033082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P04LogY) = N3.frac (345924882357) (1853098373195) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345924882357) (1853098373195))
  have hInt18 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345924882357 : Int) * (37204712422996210910296404798830587081470999499396981680385618818685206056182467329375413911322797581342632449223372930731068 : Int) * (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) = (-12870035768050980680601043710035521087331099476336106780228279364248325218401223943440186027562519983578074268106286057077883007904967276 : Int) * 1853098373195 * 36768462774135399666689230690508440877582518797599088462459347289008675545299600045757555965764198306000802456773742939453125 := rfl
  have hBridge22 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0) = N3.frac (-12870035768050980680601043710035521087331099476336106780228279364248325218401223943440186027562519983578074268106286057077883007904967276) (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12870035768050980680601043710035521087331099476336106780228279364248325218401223943440186027562519983578074268106286057077883007904967276 : Int) * (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) = (-25740071536101961361202087420071042174662198952672213560456558728496650436802447886880372055125039967156148536212572114155766015809934552 : Int) * 1 * 68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) = N3.frac (-25740071536101961361202087420071042174662198952672213560456558728496650436802447886880372055125039967156148536212572114155766015809934552) (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3038646450059705454784581013056208477662201192791237340407374216348639962921614714772142835040574221208743147884060750013577805492328930186136106500877685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345924882357 : Int) * (2936172880006248432643179596772371394715639578888671242935384311916223743258402982882563798848932092000056244901415519839049333227722534801 : Int) * (3038646450059705454784581013056208477662201192791237340407374216348639962921614714772142835040574221208743147884060750013577805492328930186136106500877685546875 : Int) = (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 1853098373195 * 1639765321697765700349852231772472282272393478458966091870761050219669885884023215331352680460726111985476097575146330877720904982508100078369140625 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) = N3.frac (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957) (3038646450059705454784581013056208477662201192791237340407374216348639962921614714772142835040574221208743147884060750013577805492328930186136106500877685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853098373195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345924882357 : Int) * (-345924882357 : Int) * (3433973580737955494508025 : Int) = (119664024233704289875449 : Int) * 1853098373195 * 1853098373195 := rfl
  have hBridge37 : (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) = N3.frac (119664024233704289875449) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P04LogY ^ 2) = (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogY) := pow_two q11EdgeS000G033082P04LogY
  have hBridge39 : (q11EdgeS000G033082P04LogY ^ 2) = N3.frac (119664024233704289875449) (3433973580737955494508025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433973580737955494508025 - (119664024233704289875449 : Int) * 1) * (3433973580737955494508025 : Int) = (3314309556504251204632576 : Int) * 1 * 3433973580737955494508025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2)) = N3.frac (3314309556504251204632576) (3433973580737955494508025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3038646450059705454784581013056208477662201192791237340407374216348639962921614714772142835040574221208743147884060750013577805492328930186136106500877685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433973580737955494508025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2932758430280746217780325118840234581256384107279026932237908940951792830140302322182497621166153663800763462674405181745671306660338648224090606796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3314309556504251204632576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 3433973580737955494508025 * (2932758430280746217780325118840234581256384107279026932237908940951792830140302322182497621166153663800763462674405181745671306660338648224090606796800000000000 : Int) = (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 3038646450059705454784581013056208477662201192791237340407374216348639962921614714772142835040574221208743147884060750013577805492328930186136106500877685546875 * (3314309556504251204632576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))) = N3.frac (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957) (2932758430280746217780325118840234581256384107279026932237908940951792830140302322182497621166153663800763462674405181745671306660338648224090606796800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2932758430280746217780325118840234581256384107279026932237908940951792830140302322182497621166153663800763462674405181745671306660338648224090606796800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * (1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 : Int) = (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 1 * 2932758430280746217780325118840234581256384107279026932237908940951792830140302322182497621166153663800763462674405181745671306660338648224090606796800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2)))) = N3.frac (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957) (1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G033082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G033082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188396686355 : Int) * 1099511627776 - (753586745419 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753586745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753586745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753586745419 : Int) = (1 : Int) * 1099511627776 * (753586745419 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) / q11EdgeS000G033082P04LogDown) = N3.frac (1) (753586745419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25740071536101961361202087420071042174662198952672213560456558728496650436802447886880372055125039967156148536212572114155766015809934552 : Int) * 1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 - (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375) * (22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000 : Int) = (-8531056523362286135596314739765686830534320732499938427938737374554323771008571641310027798557741752224157551964513447559279617715894722654077746530354533168333 : Int) * 68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 * 1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) = N3.frac (-8531056523362286135596314739765686830534320732499938427938737374554323771008571641310027798557741752224157551964513447559279617715894722654077746530354533168333) (22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8531056523362286135596314739765686830534320732499938427938737374554323771008571641310027798557741752224157551964513447559279617715894722654077746530354533168333 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000) * (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Int) = (1112039811021014188101746083604161938282455903008560821352522170543244470529664297637179698961058588354928870496121552779707749225692136335033968128400821386520501581063 : Int) * 22582239913161745876908503415069806275674157626048507378231898845328804792080327880805231682979383211265878662592919899441669061284607591325497672335360000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogK : Rat) * L2.lo)) = N3.frac (1112039811021014188101746083604161938282455903008560821352522170543244470529664297637179698961058588354928870496121552779707749225692136335033968128400821386520501581063) (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25740071536101961361202087420071042174662198952672213560456558728496650436802447886880372055125039967156148536212572114155766015809934552 : Int) * 1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 + (1015695258095975366487007540571905271624919632795076620512471785452203091626353223705348766863363845940201357354905344763097140171519208942073763405957 : Int) * 68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375) * (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) = (-42655282460394360931201367259829272904598191832262068689251887313850963895403582096091742542164998664162755485031558205140974995062514026856430555572413101324287 : Int) * 68135578551631225845002958624207258317664003728201378301598310290083510157236268373677474521536802995823461839011982349291703320458984375 * 1466379215140373108890162559420117290628192053639513466118954470475896415070151161091248810583076831900381731337202590872835653330169324112045303398400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) = N3.frac (-42655282460394360931201367259829272904598191832262068689251887313850963895403582096091742542164998664162755485031558205140974995062514026856430555572413101324287) (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753586745419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42655282460394360931201367259829272904598191832262068689251887313850963895403582096091742542164998664162755485031558205140974995062514026856430555572413101324287 : Int) * 753586745419 + (1 : Int) * 112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000) * (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) = (-42655282460244529209435840136651453936373315632121170961185815253584729646584500394083825183875066447677956090969500429428688028717637424219371511425213101324287 : Int) * 112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 * 753586745419 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) / q11EdgeS000G033082P04LogDown)) = N3.frac (-42655282460244529209435840136651453936373315632121170961185815253584729646584500394083825183875066447677956090969500429428688028717637424219371511425213101324287) (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42655282460244529209435840136651453936373315632121170961185815253584729646584500394083825183875066447677956090969500429428688028717637424219371511425213101324287 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000) * (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Int) = (1112039812549987835257718309788816212453035718091853978005496908780035235004670907021160185844207471091753909418805738721898851242174220202665158673707517093850901744377 : Int) * 112911199565808729384542517075349031378370788130242536891159494226644023960401639404026158414896916056329393312964599497208345306423037956627488361676800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) / q11EdgeS000G033082P04LogDown)) + ((q11EdgeS000G033082P04LogK : Rat) * L2.hi)) = N3.frac (1112039812549987835257718309788816212453035718091853978005496908780035235004670907021160185844207471091753909418805738721898851242174220202665158673707517093850901744377) (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108876289020 : Int) * 1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 ≤ (1112039811021014188101746083604161938282455903008560821352522170543244470529664297637179698961058588354928870496121552779707749225692136335033968128400821386520501581063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530157206703070655868733506713770874452911492753107596768709725095994478747250387128604807441633287081180430880315350112969308893173651905319729828589958190560746405888 rfl
  have hInt115 : (1112039811021014188101746083604161938282455903008560821352522170543244470529664297637179698961058588354928870496121552779707749225692136335033968128400821386520501581063 : Int) * 1099511627776 < ((1108876289020 : Int)+1) * 1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572491226556780217027189511600184510101490735081292177559019710711076067741046872676338145828844408781411300691604566851955938239863828139870586203410041809439253594111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogK : Rat) * L2.lo))) = N3.frac (1108876289020) 1099511627776 := root129_rdn_cert (1108876289020 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108876290546 : Int)-1) * 1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 < (1112039812549987835257718309788816212453035718091853978005496908780035235004670907021160185844207471091753909418805738721898851242174220202665158673707517093850901744377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115600096500984861721801523021814200950249739407070138322641697551362236232910935702645832485391460623836480174436792807459445450736616689073855347349937205393125015551 rfl
  have hInt119 : (1112039812549987835257718309788816212453035718091853978005496908780035235004670907021160185844207471091753909418805738721898851242174220202665158673707517093850901744377 : Int) * 1099511627776 ≤ (1108876290546 : Int) * 1102648433259850872895923018313955384554402227834399774327729435807070546488297259804942953270477695862591731571919916964925247133037480045190316032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987048336758866011174121495292141183604152488427329636005087738255708310255386324102297120785086235238755251397483124157465801682300863356116460684650062794606874984448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) / q11EdgeS000G033082P04LogDown)) + ((q11EdgeS000G033082P04LogK : Rat) * L2.hi))) = N3.frac (1108876290546) 1099511627776 := root129_rup_cert (1108876290546 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P04LogPositive.lo = N3.frac (277219072255) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G033082P04LogPositive.hi = N3.frac (554438145273) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108876289020 : Int) * 274877906944 = (277219072255 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogK : Rat) * L2.lo))) = q11EdgeS000G033082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108876290546 : Int) * 549755813888 = (554438145273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P04LogY * q11EdgeS000G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P04LogY) * q11EdgeS000G033082P04LogP6) / ((1 : Rat) - (q11EdgeS000G033082P04LogY ^ 2))))) + ((q11EdgeS000G033082P04LogUp - q11EdgeS000G033082P04LogDown) / q11EdgeS000G033082P04LogDown)) + ((q11EdgeS000G033082P04LogK : Rat) * L2.hi))) = q11EdgeS000G033082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P04LogValue : QI := ⟨((277219072255 : Rat) / 274877906944), ((554438145273 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P04LogValue_exact : logI q11EdgeS000G033082P04LogArgument = q11EdgeS000G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P04LogArgument q11EdgeS000G033082P04LogK q11EdgeS000G033082P04LogPositive q11EdgeS000G033082P04LogValue q11EdgeS000G033082P04LogK_exact q11EdgeS000G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04LogArgument = N3.frac (4289305106341341945304825772082867120797321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (4289305106341341945304825772082867120797321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4289305106341341945304825772082867120797320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P04LogPositive.lo = N3.frac (277219072255) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G033082P04LogPositive.hi = N3.frac (554438145273) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G033082P04LogValue.lo = N3.frac (277219072255) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G033082P04LogValue.hi = N3.frac (554438145273) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (277219072255 : Int) * 274877906944 = (277219072255 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G033082P04LogPositive.lo = q11EdgeS000G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554438145273 : Int) * 549755813888 = (554438145273 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G033082P04LogPositive.hi = q11EdgeS000G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P04AtanMagnitude : Rat := ((2069756793228552092611 : Rat) / 73565774825000000000)
def q11EdgeS000G033082P04AtanReduced : Rat := ((73565774825000000000 : Rat) / 2069756793228552092611)
def q11EdgeS000G033082P04AtanRatio : Rat := ((73565774825000000000 : Rat) / 2069756793228552092611)
def q11EdgeS000G033082P04AtanDown : Rat := ((39080159123 : Rat) / 1099511627776)
def q11EdgeS000G033082P04AtanUp : Rat := ((9770039781 : Rat) / 274877906944)
def q11EdgeS000G033082P04AtanIndex : Nat := 0
theorem q11EdgeS000G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P04AtanArgument = q11EdgeS000G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P04AtanArgument = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (2069756793228552092611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069756793228552092611 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P04AtanMagnitude = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069756793228552092611 : Int) * 73565774825000000000 = (2069756793228552092611 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082P04AtanArgument = q11EdgeS000G033082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P04AtanMagnitude = q11EdgeS000G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P04AtanMagnitude = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (2069756793228552092611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996191018403552092610 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (2069756793228552092611 : Int) = (73565774825000000000 : Int) * 1 * (2069756793228552092611 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P04AtanMagnitude) = N3.frac (73565774825000000000) (2069756793228552092611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P04AtanReduced = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hInt14 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 2069756793228552092611 = (73565774825000000000 : Int) * 2069756793228552092611 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P04AtanMagnitude) = q11EdgeS000G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P04AtanIndex_exact : atIdx q11EdgeS000G033082P04AtanReduced = q11EdgeS000G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P04AtanReduced = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2069756793228552092611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069756793228552092610 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 2069756793228552092611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1481230594628552092610 rfl
  have hBridge13 : q11EdgeS000G033082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P04AtanIndex]
theorem q11EdgeS000G033082P04AtanRatio_exact : (q11EdgeS000G033082P04AtanReduced - (q11EdgeS000G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P04AtanReduced * ((q11EdgeS000G033082P04AtanIndex : Rat) / 4)) = q11EdgeS000G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P04AtanReduced = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 2069756793228552092611) * (2069756793228552092611 : Int) = (73565774825000000000 : Int) * 2069756793228552092611 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P04AtanReduced - ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (2069756793228552092611) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2069756793228552092611 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P04AtanReduced * ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P04AtanReduced * ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (2069756793228552092611 : Int) = (73565774825000000000 : Int) * 2069756793228552092611 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P04AtanReduced - ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P04AtanReduced * ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (2069756793228552092611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P04AtanRatio = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hInt35 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2069756793228552092611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 2069756793228552092611 = (73565774825000000000 : Int) * 2069756793228552092611 := rfl
  have hBridge38 : ((q11EdgeS000G033082P04AtanReduced - ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P04AtanReduced * ((q11EdgeS000G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P04AtanDown_exact : rdn q11EdgeS000G033082P04AtanRatio = q11EdgeS000G033082P04AtanDown := by
  have hBridge1 : q11EdgeS000G033082P04AtanRatio = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hInt2 : 0 < (2069756793228552092611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39080159123 : Int) * 2069756793228552092611 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156406853067487459847 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((39080159123 : Int)+1) * 2069756793228552092611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913349940161064632763 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P04AtanRatio) = N3.frac (39080159123) 1099511627776 := root129_rdn_cert (39080159123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39080159123 : Int) * 1099511627776 = (39080159123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P04AtanRatio) = q11EdgeS000G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P04AtanUp_exact : rup q11EdgeS000G033082P04AtanRatio = q11EdgeS000G033082P04AtanUp := by
  have hBridge1 : q11EdgeS000G033082P04AtanRatio = N3.frac (73565774825000000000) (2069756793228552092611) := rfl
  have hInt2 : 0 < (2069756793228552092611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39080159124 : Int)-1) * 2069756793228552092611 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156406853067487459846 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (39080159124 : Int) * 2069756793228552092611 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913349940161064632764 rfl
  have hBridge5 : (rup q11EdgeS000G033082P04AtanRatio) = N3.frac (39080159124) 1099511627776 := root129_rup_cert (39080159124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P04AtanUp = N3.frac (9770039781) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39080159124 : Int) * 274877906944 = (9770039781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P04AtanRatio) = q11EdgeS000G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P04AtanH0 : Rat := ((8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G033082P04AtanH1 : Rat := ((2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G033082P04AtanH2 : Rat := ((1223321215219821562447291602287232667929265983960010083755730841380795104413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G033082P04AtanH3 : Rat := ((144546640661105166359775776142195204498496999914799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G033082P04AtanH4 : Rat := ((13284438686227209920605775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P04AtanP1 : Rat := ((1527258837079000129129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G033082P04AtanP2 : Rat := ((2332519555435899859679053746348398674298641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G033082P04AtanP3 : Rat := ((3562361103699058793817248580705506582579738951832482052509213689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G033082P04AtanP4 : Rat := ((5440647476490887918636306462175518247509803569284434437472471823771422532893254446881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G033082P04AtanP5 : Rat := ((8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G033082P04AtanP6 : Rat := ((12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G033082P04AtanH6_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 6 0 = q11EdgeS000G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P04AtanH5_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 5 1 = q11EdgeS000G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1527258837079000129129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH6)) = q11EdgeS000G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 5 0 q11EdgeS000G033082P04AtanH6 q11EdgeS000G033082P04AtanH5 q11EdgeS000G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc64d8646717cfaa : q11EdgeS000G033082P04AtanH4 = N3.frac (13284438686227209920605775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanH4_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 4 2 = q11EdgeS000G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH4 = N3.frac (13284438686227209920605775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc64d8646717cfaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1527258837079000129129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1527258837079000129129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH5) = N3.frac (-1527258837079000129129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1527258837079000129129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284438686227209920605775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH5)) = N3.frac (13284438686227209920605775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284438686227209920605775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284438686227209920605775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH5)) = q11EdgeS000G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 4 1 q11EdgeS000G033082P04AtanH5 q11EdgeS000G033082P04AtanH4 q11EdgeS000G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99bab9bf9ec3e856 : q11EdgeS000G033082P04AtanH3 = N3.frac (144546640661105166359775776142195204498496999914799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanH3_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 3 3 = q11EdgeS000G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH3 = N3.frac (144546640661105166359775776142195204498496999914799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99bab9bf9ec3e856
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH4 = N3.frac (13284438686227209920605775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc64d8646717cfaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1527258837079000129129 : Int) * (13284438686227209920605775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20288776379174648912717470959544921062903119975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH4) = N3.frac (-20288776379174648912717470959544921062903119975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20288776379174648912717470959544921062903119975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144546640661105166359775776142195204498496999914799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH4)) = N3.frac (144546640661105166359775776142195204498496999914799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144546640661105166359775776142195204498496999914799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144546640661105166359775776142195204498496999914799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH4)) = q11EdgeS000G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 3 2 q11EdgeS000G033082P04AtanH4 q11EdgeS000G033082P04AtanH3 q11EdgeS000G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd57cd8436f61bd6 : q11EdgeS000G033082P04AtanH2 = N3.frac (1223321215219821562447291602287232667929265983960010083755730841380795104413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanH2_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 2 4 = q11EdgeS000G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH2 = N3.frac (1223321215219821562447291602287232667929265983960010083755730841380795104413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd57cd8436f61bd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH3 = N3.frac (144546640661105166359775776142195204498496999914799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99bab9bf9ec3e856
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1527258837079000129129 : Int) * (144546640661105166359775776142195204498496999914799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-220760134319755590786713145521972707836071314958770844508451222998080071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH3) = N3.frac (-220760134319755590786713145521972707836071314958770844508451222998080071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-220760134319755590786713145521972707836071314958770844508451222998080071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223321215219821562447291602287232667929265983960010083755730841380795104413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH3)) = N3.frac (1223321215219821562447291602287232667929265983960010083755730841380795104413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223321215219821562447291602287232667929265983960010083755730841380795104413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223321215219821562447291602287232667929265983960010083755730841380795104413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH3)) = q11EdgeS000G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 2 3 q11EdgeS000G033082P04AtanH3 q11EdgeS000G033082P04AtanH2 q11EdgeS000G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_734c35843dd44ac7 : q11EdgeS000G033082P04AtanH1 = N3.frac (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanH1_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 1 5 = q11EdgeS000G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH1 = N3.frac (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_734c35843dd44ac7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH2 = N3.frac (1223321215219821562447291602287232667929265983960010083755730841380795104413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd57cd8436f61bd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1527258837079000129129 : Int) * (1223321215219821562447291602287232667929265983960010083755730841380795104413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1868328136530693912779384549862740078207066657440904844796078116281109447063942577590318037746277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH2) = N3.frac (-1868328136530693912779384549862740078207066657440904844796078116281109447063942577590318037746277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1868328136530693912779384549862740078207066657440904844796078116281109447063942577590318037746277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH2)) = N3.frac (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH2)) = q11EdgeS000G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 1 4 q11EdgeS000G033082P04AtanH2 q11EdgeS000G033082P04AtanH1 q11EdgeS000G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_49fe3914b278514b : q11EdgeS000G033082P04AtanH0 = N3.frac (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanH0_exact : hsum (-q11EdgeS000G033082P04AtanDown ^ 2) 0 6 = q11EdgeS000G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge8 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (-1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P04AtanH0 = N3.frac (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49fe3914b278514b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P04AtanH1 = N3.frac (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_734c35843dd44ac7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1527258837079000129129 : Int) * (2465196698352120451253470686075969952287916656664493044444036978918382673829575892698930892373999003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3764993442696250154363492809389963897087606930745011331115074136948283897702511696070978770293006875178732633599117258387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH1) = N3.frac (-3764993442696250154363492809389963897087606930745011331115074136948283897702511696070978770293006875178732633599117258387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3764993442696250154363492809389963897087606930745011331115074136948283897702511696070978770293006875178732633599117258387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH1)) = N3.frac (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P04AtanDown ^ 2)) * q11EdgeS000G033082P04AtanH1)) = q11EdgeS000G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P04AtanDown ^ 2) 0 5 q11EdgeS000G033082P04AtanH1 q11EdgeS000G033082P04AtanH0 q11EdgeS000G033082P04AtanH1_exact hBridge33
theorem q11EdgeS000G033082P04AtanP0_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_baa618b80cadfd12 : q11EdgeS000G033082P04AtanP1 = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP1_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP1 = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baa618b80cadfd12
  have hBridge2 : q11EdgeS000G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP0 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527258837079000129129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1527258837079000129129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP0 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 0 q11EdgeS000G033082P04AtanP0 q11EdgeS000G033082P04AtanP1 q11EdgeS000G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00fd87e29ec81878 : q11EdgeS000G033082P04AtanP2 = N3.frac (2332519555435899859679053746348398674298641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP2_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP2 = N3.frac (2332519555435899859679053746348398674298641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00fd87e29ec81878
  have hBridge2 : q11EdgeS000G033082P04AtanP1 = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baa618b80cadfd12
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1527258837079000129129 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2332519555435899859679053746348398674298641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP1 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (2332519555435899859679053746348398674298641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2332519555435899859679053746348398674298641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2332519555435899859679053746348398674298641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP1 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 1 q11EdgeS000G033082P04AtanP1 q11EdgeS000G033082P04AtanP2 q11EdgeS000G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b9789f1f53ae3e9 : q11EdgeS000G033082P04AtanP3 = N3.frac (3562361103699058793817248580705506582579738951832482052509213689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP3_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP3 = N3.frac (3562361103699058793817248580705506582579738951832482052509213689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b9789f1f53ae3e9
  have hBridge2 : q11EdgeS000G033082P04AtanP2 = N3.frac (2332519555435899859679053746348398674298641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_00fd87e29ec81878
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2332519555435899859679053746348398674298641 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3562361103699058793817248580705506582579738951832482052509213689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP2 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (3562361103699058793817248580705506582579738951832482052509213689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3562361103699058793817248580705506582579738951832482052509213689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3562361103699058793817248580705506582579738951832482052509213689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP2 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 2 q11EdgeS000G033082P04AtanP2 q11EdgeS000G033082P04AtanP3 q11EdgeS000G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6b0f23e43a46a55 : q11EdgeS000G033082P04AtanP4 = N3.frac (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP4_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP4 = N3.frac (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6b0f23e43a46a55
  have hBridge2 : q11EdgeS000G033082P04AtanP3 = N3.frac (3562361103699058793817248580705506582579738951832482052509213689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b9789f1f53ae3e9
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3562361103699058793817248580705506582579738951832482052509213689 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP3 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP3 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 3 q11EdgeS000G033082P04AtanP3 q11EdgeS000G033082P04AtanP4 q11EdgeS000G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_399dbfc04898a9b6 : q11EdgeS000G033082P04AtanP5 = N3.frac (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP5_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP5 = N3.frac (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_399dbfc04898a9b6
  have hBridge2 : q11EdgeS000G033082P04AtanP4 = N3.frac (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e6b0f23e43a46a55
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5440647476490887918636306462175518247509803569284434437472471823771422532893254446881 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP4 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP4 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 4 q11EdgeS000G033082P04AtanP4 q11EdgeS000G033082P04AtanP5 q11EdgeS000G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_708b6464a5b802a1 : q11EdgeS000G033082P04AtanP6 = N3.frac (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanP6_exact : (q11EdgeS000G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P04AtanP6 = N3.frac (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_708b6464a5b802a1
  have hBridge2 : q11EdgeS000G033082P04AtanP5 = N3.frac (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_399dbfc04898a9b6
  have hBridge3 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39080159123 : Int) * (39080159123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527258837079000129129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P04AtanDown ^ 2) = (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanDown) := pow_two q11EdgeS000G033082P04AtanDown
  have hBridge10 : (q11EdgeS000G033082P04AtanDown ^ 2) = N3.frac (1527258837079000129129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8309276937902270176901984170761900744663583841139564525843851955778471481882902543567141688673652471296649 : Int) * (1527258837079000129129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P04AtanP5 * (q11EdgeS000G033082P04AtanDown ^ 2)) = N3.frac (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P04AtanP5 * (q11EdgeS000G033082P04AtanDown ^ 2)) = q11EdgeS000G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P04AtanDown ^ 2) 5 q11EdgeS000G033082P04AtanP5 q11EdgeS000G033082P04AtanP6 q11EdgeS000G033082P04AtanP5_exact hBridge19
def q11EdgeS000G033082P04AtanSeries : QI := ⟨((5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Rat) / (45045 * 2 ^ 520)), ((5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G033082P04AtanShifted : QI := ⟨((5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Rat) / (45045 * 2 ^ 520)), ((5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G033082P04AtanPositive : QI := ⟨((4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G033082P04AtanValue : QI := ⟨((1688045111493 : Rat) / 1099511627776), ((1688045111495 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_639bfecba276a36b : q11EdgeS000G033082P04AtanSeries.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1284bede472f5d33 : q11EdgeS000G033082P04AtanSeries.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanSeries_exact : atser q11EdgeS000G033082P04AtanRatio = q11EdgeS000G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P04AtanRatio q11EdgeS000G033082P04AtanDown q11EdgeS000G033082P04AtanUp q11EdgeS000G033082P04AtanH0 q11EdgeS000G033082P04AtanP6 q11EdgeS000G033082P04AtanSeries
    q11EdgeS000G033082P04AtanDown_exact q11EdgeS000G033082P04AtanUp_exact q11EdgeS000G033082P04AtanH0_exact q11EdgeS000G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04AtanDown = N3.frac (39080159123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P04AtanUp = N3.frac (9770039781) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G033082P04AtanH0 = N3.frac (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49fe3914b278514b
  have hBridge7 : q11EdgeS000G033082P04AtanP6 = N3.frac (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_708b6464a5b802a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39080159123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39080159123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39080159123 : Int) * (8943730834128442013003396438181046180655342965222514460627119596276395726390652227695650170345384579050225758251970947289453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (349522424151021032888251167943566717422622207501034520223476352191633063276263859518100436272039685217913194841560354948444868779629719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) = N3.frac (349522424151021032888251167943566717422622207501034520223476352191633063276263859518100436272039685217913194841560354948444868779629719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39080159123 : Int) * (12690416633147976321098009665987732357870843158612708453540681201634895747255406753659687931857065287541353695709718237064988721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) = N3.frac (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat)) = N3.frac (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((349522424151021032888251167943566717422622207501034520223476352191633063276263859518100436272039685217913194841560354948444868779629719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) - ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat))) = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((349522424151021032888251167943566717422622207501034520223476352191633063276263859518100436272039685217913194841560354948444868779629719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (495943501360588831033946359825392661511528532120760574294377074113706573552257286455109466967496892328915851871159911121994795708880251683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5493106880176047094301131684378971536390914224017035146536859568194664735945918013380419953896132193752044337296144405460412643164528840784562836443166803860667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) + ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat))) = N3.frac (5493106880176047094301131684378971536390914224017035146536859568194664735945918013380419953896132193752044337296144405460412643164528840784562836443166803860667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9770039781 : Int) * 1099511627776 - (39080159123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G033082P04AtanUp - q11EdgeS000G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5493106880176047094301131684378971536390914224017035146536859568194664735945918013380419953896132193752044337296144405460412643164528840784562836443166803860667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) + ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P04AtanUp - q11EdgeS000G033082P04AtanDown)) = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P04AtanSeries.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639bfecba276a36b
  have hBridge52 : q11EdgeS000G033082P04AtanSeries.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1284bede472f5d33
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) - ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat))) = q11EdgeS000G033082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanH0) + ((q11EdgeS000G033082P04AtanDown * q11EdgeS000G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P04AtanUp - q11EdgeS000G033082P04AtanDown)) = q11EdgeS000G033082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8a667d7c98d14a8 : q11EdgeS000G033082P04AtanShifted.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ac1d709c700182d : q11EdgeS000G033082P04AtanShifted.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanShifted_exact : atanS q11EdgeS000G033082P04AtanReduced = q11EdgeS000G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P04AtanReduced q11EdgeS000G033082P04AtanRatio q11EdgeS000G033082P04AtanIndex q11EdgeS000G033082P04AtanSeries q11EdgeS000G033082P04AtanShifted
    q11EdgeS000G033082P04AtanIndex_exact q11EdgeS000G033082P04AtanRatio_exact q11EdgeS000G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04AtanSeries.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639bfecba276a36b
  have hBridge5 : q11EdgeS000G033082P04AtanSeries.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1284bede472f5d33
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P04AtanSeries.lo) = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P04AtanSeries.hi) = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P04AtanShifted.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8a667d7c98d14a8
  have hBridge17 : q11EdgeS000G033082P04AtanShifted.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ac1d709c700182d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P04AtanSeries.lo) = q11EdgeS000G033082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P04AtanSeries.hi) = q11EdgeS000G033082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bd5a5f43288d633c : q11EdgeS000G033082P04AtanPositive.lo = N3.frac (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b594d59e6717a58 : q11EdgeS000G033082P04AtanPositive.hi = N3.frac (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P04AtanPositive_exact : atanP q11EdgeS000G033082P04AtanMagnitude = q11EdgeS000G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P04AtanMagnitude q11EdgeS000G033082P04AtanReduced q11EdgeS000G033082P04AtanShifted q11EdgeS000G033082P04AtanPositive
    q11EdgeS000G033082P04AtanReduced_exact q11EdgeS000G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04AtanMagnitude = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (2069756793228552092611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996191018403552092610 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P04AtanShifted.lo = N3.frac (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8a667d7c98d14a8
  have hBridge24 : q11EdgeS000G033082P04AtanShifted.hi = N3.frac (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ac1d709c700182d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5493106880316666257750115554441555583606947400259480749873203193685115461192242883355556296254451382164539333137038809572776404492854294849036377254788644838587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P04AtanShifted.hi) = N3.frac (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5493106880176047090864243219950090937325665950427064002261966840597793956085884889772433399178989198618135731211390941621025789697390656709138902180626659697477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P04AtanShifted.lo) = N3.frac (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P04AtanPositive.lo = N3.frac (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5a5f43288d633c
  have hBridge46 : q11EdgeS000G033082P04AtanPositive.hi = N3.frac (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b594d59e6717a58
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P04AtanShifted.hi) = q11EdgeS000G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P04AtanShifted.lo) = q11EdgeS000G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P04AtanValue_exact : atanI q11EdgeS000G033082P04AtanArgument = q11EdgeS000G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P04AtanArgument q11EdgeS000G033082P04AtanMagnitude q11EdgeS000G033082P04AtanPositive q11EdgeS000G033082P04AtanValue
    q11EdgeS000G033082P04AtanMagnitude_exact q11EdgeS000G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04AtanArgument = N3.frac (2069756793228552092611) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (2069756793228552092611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069756793228552092611 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P04AtanPositive.lo = N3.frac (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd5a5f43288d633c
  have hBridge10 : q11EdgeS000G033082P04AtanPositive.hi = N3.frac (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b594d59e6717a58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688045111493 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270672557872032659012073664217921405468633281886062605298493057532515180903696088122900800093162216217925384651319458966492407330867659791353577552560666560112748749737951232 rfl
  have hInt13 : (4527501896711450081456818389222799776842602196173770093417438301392470294751578031873734657400114429713447514759792504380611966968654367864359971443322997891681698454485843057 : Int) * 1099511627776 < ((1688045111493 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2678325040781601551682808933654062670763339537394134463547004135985291756277275218371437226083244838959308429079199409005711419091320490810390092952708171839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P04AtanPositive.lo) = N3.frac (1688045111493) 1099511627776 := root129_rdn_cert (1688045111493 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688045111495 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270672646161093578567494210222813446323389160092701475463607333824679814775076185812333154885524243340435439453752637748606075098295513214478720033094100665878453218101428223 rfl
  have hInt17 : (4527501896714132179228633390920205075701429420019613792706588360822110291957727934405943193144129755750206993318516639188658906735767801249552897372350175238720987790898905999 : Int) * 1099511627776 ≤ (1688045111495 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2678324952492540632127388387649170629908583659187495593381889859693127122405895120682004871290882811836798374276766230223597751323892637387264950472174737734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G033082P04AtanPositive.hi) = N3.frac (1688045111495) 1099511627776 := root129_rup_cert (1688045111495 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P04AtanValue.lo = N3.frac (1688045111493) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082P04AtanValue.hi = N3.frac (1688045111495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688045111493 : Int) * 1099511627776 = (1688045111493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P04AtanPositive.lo) = q11EdgeS000G033082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688045111495 : Int) * 1099511627776 = (1688045111495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P04AtanPositive.hi) = q11EdgeS000G033082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P04 : EV := ⟨⟨((-50166226049 : Rat) / 68719476736), ((-802659615521 : Rat) / 1099511627776)⟩, ⟨((277219072255 : Rat) / 549755813888), ((554438145273 : Rat) / 1099511627776)⟩, ⟨((1688045111493 : Rat) / 1099511627776), ((1688045111495 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082P04AtU_exact : edge q11EdgeS000G033082P04U q11EdgeS000G033082Y = q11EdgeS000G033082P04 := by
  refine q11Edge082_exact q11EdgeS000G033082P04U q11EdgeS000G033082Y q11EdgeS000G033082P04LogArgument q11EdgeS000G033082P04AtanArgument q11EdgeS000G033082P04LogValue q11EdgeS000G033082P04AtanValue q11EdgeS000G033082P04
    q11EdgeS000G033082P04LogArgument_exact q11EdgeS000G033082P04AtanArgument_exact q11EdgeS000G033082P04LogValue_exact q11EdgeS000G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P04U = N3.frac (2069756793228552092611) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (2069756793228552092611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069756793228552092611 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P04LogValue.lo = N3.frac (277219072255) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G033082P04LogValue.hi = N3.frac (554438145273) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (277219072255 : Int) * (549755813888 : Int) = (277219072255 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) = N3.frac (277219072255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554438145273 : Int) * (1099511627776 : Int) = (554438145273 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) = N3.frac (554438145273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P04AtanValue.lo = N3.frac (1688045111493) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082P04AtanValue.hi = N3.frac (1688045111495) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((277219072255 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272536741633 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272536741633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069756793228552092611 : Int) * (-272536741633 : Int) * (687648646768491909716545372160000 : Int) = (-564084772399276505582605595373763 : Int) * 1250825601834534445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (-564084772399276505582605595373763) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1688045111493 : Int) * (4297804042303074435728408576 : Int) = (388069833020425179886640625 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.lo) = N3.frac (388069833020425179886640625) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-564084772399276505582605595373763 : Int) * 4297804042303074435728408576 + (388069833020425179886640625 : Int) * 687648646768491909716545372160000) * (687648646768491909716545372160000 : Int) = (-501993599116008476800743095373763 : Int) * 687648646768491909716545372160000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.lo)) = N3.frac (-501993599116008476800743095373763) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554438145273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545073482503 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545073482503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069756793228552092611 : Int) * (-545073482503 : Int) * (1375297293536983819433090744320000 : Int) = (-1128169543219328577931825944085333 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1128169543219328577931825944085333) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1688045111495 : Int) * (4297804042303074435728408576 : Int) = (388069833020884965979296875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.hi) = N3.frac (388069833020884965979296875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1128169543219328577931825944085333 : Int) * 4297804042303074435728408576 + (388069833020884965979296875 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (-1003987196652645388818450944085333 : Int) * 1375297293536983819433090744320000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.hi)) = N3.frac (-1003987196652645388818450944085333) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687648646768491909716545372160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-802659616784 : Int) * 687648646768491909716545372160000 ≤ (-501993599116008476800743095373763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58621231687260881495291080998912 rfl
  have hInt80 : (-501993599116008476800743095373763 : Int) * 1099511627776 < ((-802659616784 : Int)+1) * 687648646768491909716545372160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629027415081231028221254291161087 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.lo))) = N3.frac (-802659616784) 1099511627776 := root129_rdn_cert (-802659616784 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-802659615521 : Int)-1) * 1375297293536983819433090744320000 < (-1003987196652645388818450944085333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029458077424261965959559058030591 rfl
  have hInt84 : (-1003987196652645388818450944085333 : Int) * 1099511627776 ≤ (-802659615521 : Int) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345839216112721853473531686289408 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.hi))) = N3.frac (-802659615521) 1099511627776 := root129_rup_cert (-802659615521 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P04.g.lo = N3.frac (-50166226049) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-802659616784 : Int) * 68719476736 = (-50166226049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.lo))) = q11EdgeS000G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P04.g.hi = N3.frac (-802659615521) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-802659615521 : Int) * 1099511627776 = (-802659615521 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P04AtanValue.hi))) = q11EdgeS000G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P04.l.lo = N3.frac (277219072255) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277219072255 : Int) * 549755813888 = (277219072255 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.lo) = q11EdgeS000G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P04.l.hi = N3.frac (554438145273) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554438145273 : Int) * 1099511627776 = (554438145273 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P04LogValue.hi) = q11EdgeS000G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P04.a.lo = N3.frac (1688045111493) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688045111493 : Int) * 1099511627776 = (1688045111493 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082P04AtanValue.lo = q11EdgeS000G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P04.a.hi = N3.frac (1688045111495) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688045111495 : Int) * 1099511627776 = (1688045111495 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082P04AtanValue.hi = q11EdgeS000G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P04_exact : edge (q11EdgeS000G033082X - pinnedEdge 4) q11EdgeS000G033082Y = q11EdgeS000G033082P04 := by
  rw [q11EdgeS000G033082P04U_exact]
  exact q11EdgeS000G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
