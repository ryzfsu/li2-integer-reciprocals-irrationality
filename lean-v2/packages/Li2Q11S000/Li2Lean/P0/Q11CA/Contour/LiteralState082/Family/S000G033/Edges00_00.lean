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
def q11EdgeS000G033082P00U : Rat := ((2695169594145819315111 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082P00LogArgument : Rat := ((7269351064433743008412032142527441112942321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082P00AtanArgument : Rat := ((2695169594145819315111 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082P00U_exact : q11EdgeS000G033082X - pinnedEdge 0 = q11EdgeS000G033082P00U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (8 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (2695169594145819315111 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 0) = N3.frac (2695169594145819315111) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P00U = N3.frac (2695169594145819315111) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695169594145819315111 : Int) * 1250825601834534445000 = (2695169594145819315111 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 0) = q11EdgeS000G033082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P00LogArgument_exact : q11EdgeS000G033082P00U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P00LogArgument := by
  have hBridge1 : q11EdgeS000G033082P00U = N3.frac (2695169594145819315111) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695169594145819315111 : Int) * (2695169594145819315111 : Int) * (1564564686204725299141100629891458025000000 : Int) = (7263939141208140404631407142527441112942321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082P00U * q11EdgeS000G033082P00U) = N3.frac (7263939141208140404631407142527441112942321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00U ^ 2) = (q11EdgeS000G033082P00U * q11EdgeS000G033082P00U) := pow_two q11EdgeS000G033082P00U
  have hBridge8 : (q11EdgeS000G033082P00U ^ 2) = N3.frac (7263939141208140404631407142527441112942321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7263939141208140404631407142527441112942321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P00U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P00LogArgument = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 = (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P00U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P00AtanArgument_exact : q11EdgeS000G033082P00U / q11EdgeS000G033082Y = q11EdgeS000G033082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P00U = N3.frac (2695169594145819315111) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695169594145819315111 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (2695169594145819315111 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P00U / q11EdgeS000G033082Y) = N3.frac (2695169594145819315111) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P00AtanArgument = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2695169594145819315111 : Int) * 73565774825000000000 = (2695169594145819315111 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P00U / q11EdgeS000G033082Y) = q11EdgeS000G033082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P00LogK : Int := 2
def q11EdgeS000G033082P00LogDown : Rat := ((638575069171 : Rat) / 549755813888)
def q11EdgeS000G033082P00LogUp : Rat := ((1277150138343 : Rat) / 1099511627776)
def q11EdgeS000G033082P00LogY : Rat := ((88819255283 : Rat) / 1188330883059)
theorem q11EdgeS000G033082P00LogK_exact : logRed q11EdgeS000G033082P00LogArgument = q11EdgeS000G033082P00LogK := by
  have hBridge1 : q11EdgeS000G033082P00LogArgument = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (150104756039812628491109094793245514432081 : Int) * 7269351064433743008412032142527441112942321 + (-697423492755351000272910820855902704726289 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P00LogArgument.num = (7269351064433743008412032142527441112942321 : Int) ∧ q11EdgeS000G033082P00LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (150104756039812628491109094793245514432081) (-697423492755351000272910820855902704726289) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7269351064433743008412032142527441112942321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7269351064433743008412032142527441112942321 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7269351064433743008412032142527441112942321 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7269351064433743008412032142527441112942321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P00LogArgument / pow2z (2 : Int)) = N3.frac (7269351064433743008412032142527441112942321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7269351064433743008412032142527441112942321 : Int) * 3 ≤ (4 : Int) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3224981785974375761021513650681005061173037 rfl
  have hBridge42 : (q11EdgeS000G033082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6258258744818901196564402519565832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258258744818901196564402519565832099999999 rfl
  have hInt45 : (2 : Int) * 6258258744818901196564402519565832100000000 ≤ (7269351064433743008412032142527441112942321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9291535703663426632107291388450659138826963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7269351064433743008412032142527441112942321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G033082P00LogDown_exact : rdn (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK) = q11EdgeS000G033082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogArgument = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7269351064433743008412032142527441112942321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK) = N3.frac (7269351064433743008412032142527441112942321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277150138342 : Int) * 6258258744818901196564402519565832100000000 ≤ (7269351064433743008412032142527441112942321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5252095950916708958303784547852045309508096 rfl
  have hInt18 : (7269351064433743008412032142527441112942321 : Int) * 1099511627776 < ((1277150138342 : Int)+1) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006162793902192238260617971713786790491903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK)) = N3.frac (1277150138342) 1099511627776 := root129_rdn_cert (1277150138342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P00LogDown = N3.frac (638575069171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277150138342 : Int) * 549755813888 = (638575069171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK)) = q11EdgeS000G033082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P00LogUp_exact : rup (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK) = q11EdgeS000G033082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogArgument = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6258258744818901196564402519565832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7269351064433743008412032142527441112942321 : Int) * 1 * (6258258744818901196564402519565832100000000 : Int) = (7269351064433743008412032142527441112942321 : Int) * 1564564686204725299141100629891458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK) = N3.frac (7269351064433743008412032142527441112942321) (6258258744818901196564402519565832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6258258744818901196564402519565832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277150138343 : Int)-1) * 6258258744818901196564402519565832100000000 < (7269351064433743008412032142527441112942321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5252095950916708958303784547852045309508095 rfl
  have hInt18 : (7269351064433743008412032142527441112942321 : Int) * 1099511627776 ≤ (1277150138343 : Int) * 6258258744818901196564402519565832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006162793902192238260617971713786790491904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK)) = N3.frac (1277150138343) 1099511627776 := root129_rup_cert (1277150138343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P00LogUp = N3.frac (1277150138343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277150138343 : Int) * 1099511627776 = (1277150138343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P00LogArgument / pow2z q11EdgeS000G033082P00LogK)) = q11EdgeS000G033082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P00LogY_exact : logCoordinate q11EdgeS000G033082P00LogDown = q11EdgeS000G033082P00LogY := by
  have hBridge1 : q11EdgeS000G033082P00LogDown = N3.frac (638575069171) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638575069171 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88819255283 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P00LogDown - (1 : Rat)) = N3.frac (88819255283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638575069171 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188330883059 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P00LogDown + (1 : Rat)) = N3.frac (1188330883059) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88819255283 : Int) * 549755813888 * (1188330883059 : Int) = (88819255283 : Int) * 549755813888 * (1188330883059 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P00LogDown - (1 : Rat)) / (q11EdgeS000G033082P00LogDown + (1 : Rat))) = N3.frac (88819255283) (1188330883059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P00LogDown = ((q11EdgeS000G033082P00LogDown - (1 : Rat)) / (q11EdgeS000G033082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P00LogDown = N3.frac (88819255283) (1188330883059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt23 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88819255283 : Int) * 1188330883059 = (88819255283 : Int) * 1188330883059 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P00LogDown = q11EdgeS000G033082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P00LogH0 : Rat := ((21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988 : Rat) / 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115)
def q11EdgeS000G033082P00LogH1 : Rat := ((5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257 : Rat) / 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915)
def q11EdgeS000G033082P00LogH2 : Rat := ((2198957871374184745210988826436363567365598570156556217807756149246779168 : Rat) / 10950900646233999535901118111803121176092631718854761780913731256945249715)
def q11EdgeS000G033082P00LogH3 : Rat := ((222535119296665513846655977680625181163493578605 : Rat) / 1550975960525461115413254640518223802867890357503)
def q11EdgeS000G033082P00LogH4 : Rat := ((17513392710360101656412 : Rat) / 156903365292420303688609)
def q11EdgeS000G033082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P00LogP1 : Rat := ((7888860109026723410089 : Rat) / 1412130287631782733197481)
def q11EdgeS000G033082P00LogP2 : Rat := ((62234113819793126368655834620048784866987921 : Rat) / 1994111949247021434102755966380573460830144745361)
def q11EdgeS000G033082P00LogP3 : Rat := ((490956217933594716987216875645297019835358008140930044531092534969 : Rat) / 2815945880460171309231716085892231159566676727705510172234959466071635641)
def q11EdgeS000G033082P00LogP4 : Rat := ((3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241 : Rat) / 3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321)
def q11EdgeS000G033082P00LogP5 : Rat := ((30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449 : Rat) / 5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401)
def q11EdgeS000G033082P00LogP6 : Rat := ((241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961 : Rat) / 7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881)
theorem q11EdgeS000G033082P00LogH6_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 6 0 = q11EdgeS000G033082P00LogH6 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P00LogH5_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 5 1 = q11EdgeS000G033082P00LogH5 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412130287631782733197481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH6)) = q11EdgeS000G033082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 5 0 q11EdgeS000G033082P00LogH6 q11EdgeS000G033082P00LogH5 q11EdgeS000G033082P00LogH6_exact hBridge32
theorem q11EdgeS000G033082P00LogH4_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 4 2 = q11EdgeS000G033082P00LogH4 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH4 = N3.frac (17513392710360101656412) (156903365292420303688609) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (1 : Int) * (1412130287631782733197481 : Int) = (717169100820611219099 : Int) * 1412130287631782733197481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH5) = N3.frac (717169100820611219099) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156903365292420303688609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1412130287631782733197481 + (717169100820611219099 : Int) * 9) * (156903365292420303688609 : Int) = (17513392710360101656412 : Int) * 9 * 1412130287631782733197481 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH5)) = N3.frac (17513392710360101656412) (156903365292420303688609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156903365292420303688609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156903365292420303688609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17513392710360101656412 : Int) * 156903365292420303688609 = (17513392710360101656412 : Int) * 156903365292420303688609 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH5)) = q11EdgeS000G033082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 4 1 q11EdgeS000G033082P00LogH5 q11EdgeS000G033082P00LogH4 q11EdgeS000G033082P00LogH5_exact hBridge32
theorem q11EdgeS000G033082P00LogH3_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 3 3 = q11EdgeS000G033082P00LogH3 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH3 = N3.frac (222535119296665513846655977680625181163493578605) (1550975960525461115413254640518223802867890357503) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH4 = N3.frac (17513392710360101656412) (156903365292420303688609) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156903365292420303688609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221567994360780159344750662931174828981127193929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (17513392710360101656412 : Int) * (221567994360780159344750662931174828981127193929 : Int) = (138160705126479214557902107064336026052340668 : Int) * 1412130287631782733197481 * 156903365292420303688609 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH4) = N3.frac (138160705126479214557902107064336026052340668) (221567994360780159344750662931174828981127193929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221567994360780159344750662931174828981127193929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1550975960525461115413254640518223802867890357503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221567994360780159344750662931174828981127193929 + (138160705126479214557902107064336026052340668 : Int) * 7) * (1550975960525461115413254640518223802867890357503 : Int) = (222535119296665513846655977680625181163493578605 : Int) * 7 * 221567994360780159344750662931174828981127193929 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH4)) = N3.frac (222535119296665513846655977680625181163493578605) (1550975960525461115413254640518223802867890357503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1550975960525461115413254640518223802867890357503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1550975960525461115413254640518223802867890357503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222535119296665513846655977680625181163493578605 : Int) * 1550975960525461115413254640518223802867890357503 = (222535119296665513846655977680625181163493578605 : Int) * 1550975960525461115413254640518223802867890357503 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH4)) = q11EdgeS000G033082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 3 2 q11EdgeS000G033082P00LogH4 q11EdgeS000G033082P00LogH3 q11EdgeS000G033082P00LogH4_exact hBridge32
theorem q11EdgeS000G033082P00LogH2_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 2 4 = q11EdgeS000G033082P00LogH2 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH2 = N3.frac (2198957871374184745210988826436363567365598570156556217807756149246779168) (10950900646233999535901118111803121176092631718854761780913731256945249715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH3 = N3.frac (222535119296665513846655977680625181163493578605) (1550975960525461115413254640518223802867890357503) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1550975960525461115413254640518223802867890357503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2190180129246799907180223622360624235218526343770952356182746251389049943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (222535119296665513846655977680625181163493578605 : Int) * (2190180129246799907180223622360624235218526343770952356182746251389049943 : Int) = (1755548425476967606153040815147866429414445277120772325001979571545845 : Int) * 1412130287631782733197481 * 1550975960525461115413254640518223802867890357503 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH3) = N3.frac (1755548425476967606153040815147866429414445277120772325001979571545845) (2190180129246799907180223622360624235218526343770952356182746251389049943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2190180129246799907180223622360624235218526343770952356182746251389049943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10950900646233999535901118111803121176092631718854761780913731256945249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2190180129246799907180223622360624235218526343770952356182746251389049943 + (1755548425476967606153040815147866429414445277120772325001979571545845 : Int) * 5) * (10950900646233999535901118111803121176092631718854761780913731256945249715 : Int) = (2198957871374184745210988826436363567365598570156556217807756149246779168 : Int) * 5 * 2190180129246799907180223622360624235218526343770952356182746251389049943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH3)) = N3.frac (2198957871374184745210988826436363567365598570156556217807756149246779168) (10950900646233999535901118111803121176092631718854761780913731256945249715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10950900646233999535901118111803121176092631718854761780913731256945249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10950900646233999535901118111803121176092631718854761780913731256945249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2198957871374184745210988826436363567365598570156556217807756149246779168 : Int) * 10950900646233999535901118111803121176092631718854761780913731256945249715 = (2198957871374184745210988826436363567365598570156556217807756149246779168 : Int) * 10950900646233999535901118111803121176092631718854761780913731256945249715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH3)) = q11EdgeS000G033082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 2 3 q11EdgeS000G033082P00LogH3 q11EdgeS000G033082P00LogH2 q11EdgeS000G033082P00LogH3_exact hBridge32
theorem q11EdgeS000G033082P00LogH1_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 1 5 = q11EdgeS000G033082P00LogH1 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH1 = N3.frac (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257) (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH2 = N3.frac (2198957871374184745210988826436363567365598570156556217807756149246779168) (10950900646233999535901118111803121176092631718854761780913731256945249715) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10950900646233999535901118111803121176092631718854761780913731256945249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (2198957871374184745210988826436363567365598570156556217807756149246779168 : Int) * (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) = (17347271032914122701856465394232874406849460567088104099460768605332826047308642480168886225952 : Int) * 1412130287631782733197481 * 10950900646233999535901118111803121176092631718854761780913731256945249715 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH2) = N3.frac (17347271032914122701856465394232874406849460567088104099460768605332826047308642480168886225952) (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 + (17347271032914122701856465394232874406849460567088104099460768605332826047308642480168886225952 : Int) * 3) * (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) = (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257 : Int) * 3 * 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH2)) = N3.frac (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257) (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257 : Int) * 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 = (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257 : Int) * 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH2)) = q11EdgeS000G033082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 1 4 q11EdgeS000G033082P00LogH2 q11EdgeS000G033082P00LogH1 q11EdgeS000G033082P00LogH2_exact hBridge32
theorem q11EdgeS000G033082P00LogH0_exact : hsum (q11EdgeS000G033082P00LogY ^ 2) 0 6 = q11EdgeS000G033082P00LogH0 := by
  have hBridge1 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt2 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge6 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge8 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P00LogH0 = N3.frac (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988) (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P00LogH1 = N3.frac (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257) (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915) := rfl
  have hInt19 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7888860109026723410089 : Int) * (5172046764164078514382419771285138232630692703277303892924406260135915427822854597034494204215257 : Int) * (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) = (40801553399834744449533696244006865956071228131463338928359575284312995190715837229907823048468612228380951025241527873 : Int) * 1412130287631782733197481 * 15464098479393493175041689917672716074671529728130647366474836474591747805326637863662975953967915 := rfl
  have hBridge23 : ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH1) = N3.frac (40801553399834744449533696244006865956071228131463338928359575284312995190715837229907823048468612228380951025241527873) (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 + (40801553399834744449533696244006865956071228131463338928359575284312995190715837229907823048468612228380951025241527873 : Int) * 1) * (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) = (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988 : Int) * 1 * 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH1)) = N3.frac (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988) (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988 : Int) * 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 = (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988 : Int) * 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P00LogY ^ 2) * q11EdgeS000G033082P00LogH1)) = q11EdgeS000G033082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 0 5 q11EdgeS000G033082P00LogH1 q11EdgeS000G033082P00LogH0 q11EdgeS000G033082P00LogH1_exact hBridge32
theorem q11EdgeS000G033082P00LogP0_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P00LogP0 := by
  have hBridge1 : q11EdgeS000G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P00LogP1_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P00LogP1 := by
  have hBridge1 : q11EdgeS000G033082P00LogP1 = N3.frac (7888860109026723410089) (1412130287631782733197481) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7888860109026723410089 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP0 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7888860109026723410089 : Int) * 1412130287631782733197481 = (7888860109026723410089 : Int) * 1412130287631782733197481 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP0 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 0 q11EdgeS000G033082P00LogP0 q11EdgeS000G033082P00LogP1 q11EdgeS000G033082P00LogP0_exact hBridge19
theorem q11EdgeS000G033082P00LogP2_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P00LogP2 := by
  have hBridge1 : q11EdgeS000G033082P00LogP2 = N3.frac (62234113819793126368655834620048784866987921) (1994111949247021434102755966380573460830144745361) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP1 = N3.frac (7888860109026723410089) (1412130287631782733197481) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994111949247021434102755966380573460830144745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7888860109026723410089 : Int) * (7888860109026723410089 : Int) * (1994111949247021434102755966380573460830144745361 : Int) = (62234113819793126368655834620048784866987921 : Int) * 1412130287631782733197481 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP1 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (62234113819793126368655834620048784866987921) (1994111949247021434102755966380573460830144745361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994111949247021434102755966380573460830144745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994111949247021434102755966380573460830144745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62234113819793126368655834620048784866987921 : Int) * 1994111949247021434102755966380573460830144745361 = (62234113819793126368655834620048784866987921 : Int) * 1994111949247021434102755966380573460830144745361 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP1 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 1 q11EdgeS000G033082P00LogP1 q11EdgeS000G033082P00LogP2 q11EdgeS000G033082P00LogP1_exact hBridge19
theorem q11EdgeS000G033082P00LogP3_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P00LogP3 := by
  have hBridge1 : q11EdgeS000G033082P00LogP3 = N3.frac (490956217933594716987216875645297019835358008140930044531092534969) (2815945880460171309231716085892231159566676727705510172234959466071635641) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP2 = N3.frac (62234113819793126368655834620048784866987921) (1994111949247021434102755966380573460830144745361) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (1994111949247021434102755966380573460830144745361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2815945880460171309231716085892231159566676727705510172234959466071635641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62234113819793126368655834620048784866987921 : Int) * (7888860109026723410089 : Int) * (2815945880460171309231716085892231159566676727705510172234959466071635641 : Int) = (490956217933594716987216875645297019835358008140930044531092534969 : Int) * 1994111949247021434102755966380573460830144745361 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP2 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (490956217933594716987216875645297019835358008140930044531092534969) (2815945880460171309231716085892231159566676727705510172234959466071635641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2815945880460171309231716085892231159566676727705510172234959466071635641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2815945880460171309231716085892231159566676727705510172234959466071635641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490956217933594716987216875645297019835358008140930044531092534969 : Int) * 2815945880460171309231716085892231159566676727705510172234959466071635641 = (490956217933594716987216875645297019835358008140930044531092534969 : Int) * 2815945880460171309231716085892231159566676727705510172234959466071635641 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP2 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 2 q11EdgeS000G033082P00LogP2 q11EdgeS000G033082P00LogP3 q11EdgeS000G033082P00LogP2_exact hBridge19
theorem q11EdgeS000G033082P00LogP4_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P00LogP4 := by
  have hBridge1 : q11EdgeS000G033082P00LogP4 = N3.frac (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241) (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP3 = N3.frac (490956217933594716987216875645297019835358008140930044531092534969) (2815945880460171309231716085892231159566676727705510172234959466071635641) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (2815945880460171309231716085892231159566676727705510172234959466071635641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490956217933594716987216875645297019835358008140930044531092534969 : Int) * (7888860109026723410089 : Int) * (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 : Int) = (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241 : Int) * 2815945880460171309231716085892231159566676727705510172234959466071635641 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP3 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241) (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241 : Int) * 3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 = (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241 : Int) * 3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP3 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 3 q11EdgeS000G033082P00LogP3 q11EdgeS000G033082P00LogP4 q11EdgeS000G033082P00LogP3_exact hBridge19
theorem q11EdgeS000G033082P00LogP5_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P00LogP5 := by
  have hBridge1 : q11EdgeS000G033082P00LogP5 = N3.frac (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449) (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP4 = N3.frac (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241) (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3873084922934965798161183781001770584374388126921950117774609783390497069144183159902241 : Int) * (7888860109026723410089 : Int) * (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 : Int) = (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449 : Int) * 3976482466129755387867863121687269847772679072947880751379243664895020864226849736370479531020321 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP4 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449) (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449 : Int) * 5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 = (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449 : Int) * 5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP4 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 4 q11EdgeS000G033082P00LogP4 q11EdgeS000G033082P00LogP5 q11EdgeS000G033082P00LogP4_exact hBridge19
theorem q11EdgeS000G033082P00LogP6_exact : (q11EdgeS000G033082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P00LogP6 := by
  have hBridge1 : q11EdgeS000G033082P00LogP6 = N3.frac (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961) (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881) := rfl
  have hBridge2 : q11EdgeS000G033082P00LogP5 = N3.frac (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449) (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401) := rfl
  have hBridge3 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hInt4 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge8 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge10 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge9.trans hBridge8
  have hInt11 : (5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30554225147414492923098222334664110537742135098319135190024158827523315843766457013546649959455264447393109449 : Int) * (7888860109026723410089 : Int) * (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 : Int) = (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961 : Int) * 5615311328658552216072958393567364124022708002909025665733861906020430158615086209207114272180204867978882348182717011401 * 1412130287631782733197481 := rfl
  have hBridge15 : (q11EdgeS000G033082P00LogP5 * (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961) (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961 : Int) * 7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 = (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961 : Int) * 7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 := rfl
  have hBridge19 : (q11EdgeS000G033082P00LogP5 * (q11EdgeS000G033082P00LogY ^ 2)) = q11EdgeS000G033082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00LogY ^ 2) 5 q11EdgeS000G033082P00LogP5 q11EdgeS000G033082P00LogP6 q11EdgeS000G033082P00LogP5_exact hBridge19
def q11EdgeS000G033082P00LogPositive : QI := ⟨((211114395847 : Rat) / 137438953472), ((844457583389 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P00LogPositive_exact : logPos q11EdgeS000G033082P00LogArgument q11EdgeS000G033082P00LogK = q11EdgeS000G033082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P00LogArgument q11EdgeS000G033082P00LogK q11EdgeS000G033082P00LogDown q11EdgeS000G033082P00LogUp q11EdgeS000G033082P00LogY q11EdgeS000G033082P00LogH0 q11EdgeS000G033082P00LogP6 q11EdgeS000G033082P00LogPositive
    q11EdgeS000G033082P00LogDown_exact q11EdgeS000G033082P00LogUp_exact q11EdgeS000G033082P00LogY_exact q11EdgeS000G033082P00LogH0_exact q11EdgeS000G033082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00LogDown = N3.frac (638575069171) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P00LogUp = N3.frac (1277150138343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P00LogY = N3.frac (88819255283) (1188330883059) := rfl
  have hBridge7 : q11EdgeS000G033082P00LogH0 = N3.frac (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988) (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115) := rfl
  have hBridge8 : q11EdgeS000G033082P00LogP6 = N3.frac (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961) (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638575069171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638575069170 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188330883059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188330883058 rfl
  have hInt15 : (0 : Int) * 1188330883059 ≤ (88819255283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88819255283 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G033082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88819255283 : Int) * (21878123387071982251399927449005978459377713461666563150115600320919319167582717761924241103749265321035145638402474349988 : Int) * (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) = (1943198626229319013483935240220940965376668177272588107055358155864529734392084466915287587899947684972719550272353377590443659986604 : Int) * 1188330883059 * 21837321833672147506950393752761971593421642233535099811187240745635006172392001924694333280700796708806764687377232822115 := rfl
  have hBridge21 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0) = N3.frac (1943198626229319013483935240220940965376668177272588107055358155864529734392084466915287587899947684972719550272353377590443659986604) (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1943198626229319013483935240220940965376668177272588107055358155864529734392084466915287587899947684972719550272353377590443659986604 : Int) * (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) = (3886397252458638026967870480441881930753336354545176214110716311729059468784168933830575175799895369945439100544706755180887319973208 : Int) * 1 * 25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) = N3.frac (3886397252458638026967870480441881930753336354545176214110716311729059468784168933830575175799895369945439100544706755180887319973208) (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9422930581754673178957243407530257453735621362629372012268727341524245391022434543940134674806855852898159663995681917265561491087576279615160858152975294979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88819255283 : Int) * (241038007927659350798058364837190491671036596531589127940326543905007744165462054035933481560848700424284088428564697971798487830961 : Int) * (9422930581754673178957243407530257453735621362629372012268727341524245391022434543940134674806855852898159663995681917265561491087576279615160858152975294979 : Int) = (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 1188330883059 * 7929551201680609404862271388635940585755273069066413298958089063553958090873542513645667548052575073539562073854515615503148603916987077061480881 := rfl
  have hBridge31 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) = N3.frac (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963) (9422930581754673178957243407530257453735621362629372012268727341524245391022434543940134674806855852898159663995681917265561491087576279615160858152975294979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188330883059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88819255283 : Int) * (88819255283 : Int) * (1412130287631782733197481 : Int) = (7888860109026723410089 : Int) * 1188330883059 * 1188330883059 := rfl
  have hBridge36 : (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) = N3.frac (7888860109026723410089) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G033082P00LogY ^ 2) = (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogY) := pow_two q11EdgeS000G033082P00LogY
  have hBridge38 : (q11EdgeS000G033082P00LogY ^ 2) = N3.frac (7888860109026723410089) (1412130287631782733197481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412130287631782733197481 - (7888860109026723410089 : Int) * 1) * (1412130287631782733197481 : Int) = (1404241427522756009787392 : Int) * 1 * 1412130287631782733197481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2)) = N3.frac (1404241427522756009787392) (1412130287631782733197481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9422930581754673178957243407530257453735621362629372012268727341524245391022434543940134674806855852898159663995681917265561491087576279615160858152975294979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412130287631782733197481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9370289418380719824163931022384358454495412811952173881847066231026600939411175525385963053576135045710245964768279149425260656956616850386739971766330851328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404241427522756009787392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 1412130287631782733197481 * (9370289418380719824163931022384358454495412811952173881847066231026600939411175525385963053576135045710245964768279149425260656956616850386739971766330851328 : Int) = (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 9422930581754673178957243407530257453735621362629372012268727341524245391022434543940134674806855852898159663995681917265561491087576279615160858152975294979 * (1404241427522756009787392 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))) = N3.frac (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963) (9370289418380719824163931022384358454495412811952173881847066231026600939411175525385963053576135045710245964768279149425260656956616850386739971766330851328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9370289418380719824163931022384358454495412811952173881847066231026600939411175525385963053576135045710245964768279149425260656956616850386739971766330851328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * (4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 : Int) = (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 1 * 9370289418380719824163931022384358454495412811952173881847066231026600939411175525385963053576135045710245964768279149425260656956616850386739971766330851328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2)))) = N3.frac (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963) (4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G033082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G033082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G033082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G033082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277150138343 : Int) * 549755813888 - (638575069171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277150138342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638575069171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277150138342 : Int) = (1 : Int) * 1099511627776 * (638575069171 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) / q11EdgeS000G033082P00LogDown) = N3.frac (1) (1277150138342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3886397252458638026967870480441881930753336354545176214110716311729059468784168933830575175799895369945439100544706755180887319973208 : Int) * 4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 - (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785) * (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) = (24558480115707906578671480241178061766798041770349957250050137589493447101507639923338409454095000962271134023968084177486886194280672167212089231158115277207 : Int) * 25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 * 4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) = N3.frac (24558480115707906578671480241178061766798041770349957250050137589493447101507639923338409454095000962271134023968084177486886194280672167212089231158115277207) (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G033082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24558480115707906578671480241178061766798041770349957250050137589493447101507639923338409454095000962271134023968084177486886194280672167212089231158115277207 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) * (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Int) = (24021446162610331228768253551834995390357288162316296429006385728645514747958256099723047090273853774437597762895874482880235575684556480728587867183990365261438843377852391 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogK : Rat) * L2.lo)) = N3.frac (24021446162610331228768253551834995390357288162316296429006385728645514747958256099723047090273853774437597762895874482880235575684556480728587867183990365261438843377852391) (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3886397252458638026967870480441881930753336354545176214110716311729059468784168933830575175799895369945439100544706755180887319973208 : Int) * 4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 + (21408816359032553675194795687207973012230084724574687128199211293479990531124127969067116353959994021123278862651634218438962225291494010216963 : Int) * 25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785) * (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) = (24558480115709405195816612519935325402496146328460813355980857817592421046298183522675588143052835660415911223549562807007271808675962894567859635738830464617 : Int) * 25949963938251204167627266748327390623844613430698734261899837962454072484541503233480844686108430275341183563143805150155756614049785 * 4685144709190359912081965511192179227247706405976086940923533115513300469705587762692981526788067522855122982384139574712630328478308425193369985883165425664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) = N3.frac (24558480115709405195816612519935325402496146328460813355980857817592421046298183522675588143052835660415911223549562807007271808675962894567859635738830464617) (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277150138342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24558480115709405195816612519935325402496146328460813355980857817592421046298183522675588143052835660415911223549562807007271808675962894567859635738830464617 : Int) * 1277150138342 + (1 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) * (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) = (24558480115837800487723750384638455273013574763516668315627004484440560633611841846516621486730570869570934563310507437767043782638745370813788043574668191337 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 * 1277150138342 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) / q11EdgeS000G033082P00LogDown)) = N3.frac (24558480115837800487723750384638455273013574763516668315627004484440560633611841846516621486730570869570934563310507437767043782638745370813788043574668191337) (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G033082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24558480115837800487723750384638455273013574763516668315627004484440560633611841846516621486730570869570934563310507437767043782638745370813788043574668191337 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240) * (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Int) = (24021446162622718877291606200866035458035860872253407674303265148293250307228051445150001652033321953252324520538390427063586729737764161796205563508342105516178213629681689 : Int) * 163980064821662596922868792891726272953669724209163042932323659042965516439695571694254353437582363299929304383444885114942061496740794881767949505910789898240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) / q11EdgeS000G033082P00LogDown)) + ((q11EdgeS000G033082P00LogK : Rat) * L2.hi)) = N3.frac (24021446162622718877291606200866035458035860872253407674303265148293250307228051445150001652033321953252324520538390427063586729737764161796205563508342105516178213629681689) (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688915166776 : Int) * 15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 ≤ (24021446162610331228768253551834995390357288162316296429006385728645514747958256099723047090273853774437597762895874482880235575684556480728587867183990365261438843377852391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6977130105710553609614904792135172536189982757575067482166324092635279659951878959650256963087901736298282227112495774704589641523748121812237466078802486257200655463612416 rfl
  have hInt114 : (24021446162610331228768253551834995390357288162316296429006385728645514747958256099723047090273853774437597762895874482880235575684556480728587867183990365261438843377852391 : Int) * 1099511627776 < ((1688915166776 : Int)+1) * 15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8661227516594610434085198289732643716868424473675985653927164509332104338889938104087073801452042273475859502570892469441954004024194505309492337570221513742799344536387583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogK : Rat) * L2.lo))) = N3.frac (1688915166776) 1099511627776 := root129_rdn_cert (1688915166776 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688915166778 : Int)-1) * 15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 < (24021446162622718877291606200866035458035860872253407674303265148293250307228051445150001652033321953252324520538390427063586729737764161796205563508342105516178213629681689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959136075633823450915295673812042142456251433890329416148756775798301861889069802454506067202413342709494590499093922208563520818396302741741657896608370479183141130993663 rfl
  have hInt118 : (24021446162622718877291606200866035458035860872253407674303265148293250307228051445150001652033321953252324520538390427063586729737764161796205563508342105516178213629681689 : Int) * 1099511627776 ≤ (1688915166778 : Int) * 15638357622305164043700103081867816253058407231251053136093488601967383998841817063737330764539944009774141729683388244146543645547942627121729803649024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10679221546671340592784807408055774110602155797360723719944731826169082136952747261282824697337530667064647139184294321937980124729546324379988145752415629520816858869006336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) / q11EdgeS000G033082P00LogDown)) + ((q11EdgeS000G033082P00LogK : Rat) * L2.hi))) = N3.frac (1688915166778) 1099511627776 := root129_rup_cert (1688915166778 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G033082P00LogPositive.lo = N3.frac (211114395847) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G033082P00LogPositive.hi = N3.frac (844457583389) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688915166776 : Int) * 137438953472 = (211114395847 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogK : Rat) * L2.lo))) = q11EdgeS000G033082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688915166778 : Int) * 549755813888 = (844457583389 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P00LogY * q11EdgeS000G033082P00LogP6) / ((1 : Rat) - (q11EdgeS000G033082P00LogY ^ 2))))) + ((q11EdgeS000G033082P00LogUp - q11EdgeS000G033082P00LogDown) / q11EdgeS000G033082P00LogDown)) + ((q11EdgeS000G033082P00LogK : Rat) * L2.hi))) = q11EdgeS000G033082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G033082P00LogValue : QI := ⟨((211114395847 : Rat) / 137438953472), ((844457583389 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P00LogValue_exact : logI q11EdgeS000G033082P00LogArgument = q11EdgeS000G033082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P00LogArgument q11EdgeS000G033082P00LogK q11EdgeS000G033082P00LogPositive q11EdgeS000G033082P00LogValue q11EdgeS000G033082P00LogK_exact q11EdgeS000G033082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00LogArgument = N3.frac (7269351064433743008412032142527441112942321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (7269351064433743008412032142527441112942321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7269351064433743008412032142527441112942320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P00LogPositive.lo = N3.frac (211114395847) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G033082P00LogPositive.hi = N3.frac (844457583389) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G033082P00LogValue.lo = N3.frac (211114395847) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G033082P00LogValue.hi = N3.frac (844457583389) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (211114395847 : Int) * 137438953472 = (211114395847 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G033082P00LogPositive.lo = q11EdgeS000G033082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844457583389 : Int) * 549755813888 = (844457583389 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G033082P00LogPositive.hi = q11EdgeS000G033082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P00AtanMagnitude : Rat := ((2695169594145819315111 : Rat) / 73565774825000000000)
def q11EdgeS000G033082P00AtanReduced : Rat := ((73565774825000000000 : Rat) / 2695169594145819315111)
def q11EdgeS000G033082P00AtanRatio : Rat := ((73565774825000000000 : Rat) / 2695169594145819315111)
def q11EdgeS000G033082P00AtanDown : Rat := ((15005813549 : Rat) / 549755813888)
def q11EdgeS000G033082P00AtanUp : Rat := ((30011627099 : Rat) / 1099511627776)
def q11EdgeS000G033082P00AtanIndex : Nat := 0
theorem q11EdgeS000G033082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P00AtanArgument = q11EdgeS000G033082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P00AtanArgument = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (2695169594145819315111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695169594145819315111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P00AtanMagnitude = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695169594145819315111 : Int) * 73565774825000000000 = (2695169594145819315111 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082P00AtanArgument = q11EdgeS000G033082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P00AtanMagnitude = q11EdgeS000G033082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P00AtanMagnitude = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (2695169594145819315111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621603819320819315110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (2695169594145819315111 : Int) = (73565774825000000000 : Int) * 1 * (2695169594145819315111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P00AtanMagnitude) = N3.frac (73565774825000000000) (2695169594145819315111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P00AtanReduced = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hInt14 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 2695169594145819315111 = (73565774825000000000 : Int) * 2695169594145819315111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P00AtanMagnitude) = q11EdgeS000G033082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P00AtanIndex_exact : atIdx q11EdgeS000G033082P00AtanReduced = q11EdgeS000G033082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P00AtanReduced = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2695169594145819315111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695169594145819315110 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 2695169594145819315111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2106643395545819315110 rfl
  have hBridge13 : q11EdgeS000G033082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P00AtanIndex]
theorem q11EdgeS000G033082P00AtanRatio_exact : (q11EdgeS000G033082P00AtanReduced - (q11EdgeS000G033082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P00AtanReduced * ((q11EdgeS000G033082P00AtanIndex : Rat) / 4)) = q11EdgeS000G033082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P00AtanReduced = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 2695169594145819315111) * (2695169594145819315111 : Int) = (73565774825000000000 : Int) * 2695169594145819315111 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P00AtanReduced - ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (2695169594145819315111) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2695169594145819315111 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P00AtanReduced * ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P00AtanReduced * ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (2695169594145819315111 : Int) = (73565774825000000000 : Int) * 2695169594145819315111 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P00AtanReduced - ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P00AtanReduced * ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (2695169594145819315111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P00AtanRatio = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hInt35 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2695169594145819315111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 2695169594145819315111 = (73565774825000000000 : Int) * 2695169594145819315111 := rfl
  have hBridge38 : ((q11EdgeS000G033082P00AtanReduced - ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P00AtanReduced * ((q11EdgeS000G033082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P00AtanDown_exact : rdn q11EdgeS000G033082P00AtanRatio = q11EdgeS000G033082P00AtanDown := by
  have hBridge1 : q11EdgeS000G033082P00AtanRatio = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hInt2 : 0 < (2695169594145819315111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30011627098 : Int) * 2695169594145819315111 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1066098418402911522122 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((30011627098 : Int)+1) * 2695169594145819315111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1629071175742907792988 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P00AtanRatio) = N3.frac (30011627098) 1099511627776 := root129_rdn_cert (30011627098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30011627098 : Int) * 549755813888 = (15005813549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P00AtanRatio) = q11EdgeS000G033082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P00AtanUp_exact : rup q11EdgeS000G033082P00AtanRatio = q11EdgeS000G033082P00AtanUp := by
  have hBridge1 : q11EdgeS000G033082P00AtanRatio = N3.frac (73565774825000000000) (2695169594145819315111) := rfl
  have hInt2 : 0 < (2695169594145819315111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30011627099 : Int)-1) * 2695169594145819315111 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066098418402911522121 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (30011627099 : Int) * 2695169594145819315111 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1629071175742907792989 rfl
  have hBridge5 : (rup q11EdgeS000G033082P00AtanRatio) = N3.frac (30011627099) 1099511627776 := root129_rup_cert (30011627099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P00AtanUp = N3.frac (30011627099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30011627099 : Int) * 1099511627776 = (30011627099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P00AtanRatio) = q11EdgeS000G033082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P00AtanH0 : Rat := ((8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G033082P00AtanH1 : Rat := ((9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G033082P00AtanH2 : Rat := ((19121465460618118085512985084440298197637045014083540789425709381693740317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G033082P00AtanH3 : Rat := ((9037804355808198316907323364176391392512277141039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G033082P00AtanH4 : Rat := ((3322519433977824062663375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P00AtanP1 : Rat := ((225174440267351975401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082P00AtanP2 : Rat := ((50703528549715262759104979630816909110801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082P00AtanP3 : Rat := ((11417138660761834968801694824307090154590281472565721735406201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082P00AtanP4 : Rat := ((2570847807391790736854143289612939730704638243907271974452976376462569680494861601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082P00AtanP5 : Rat := ((578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082P00AtanP6 : Rat := ((130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082P00AtanH6_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 6 0 = q11EdgeS000G033082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P00AtanH5_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 5 1 = q11EdgeS000G033082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-225174440267351975401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH6)) = q11EdgeS000G033082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 5 0 q11EdgeS000G033082P00AtanH6 q11EdgeS000G033082P00AtanH5 q11EdgeS000G033082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_460fe931ad4fcd93 : q11EdgeS000G033082P00AtanH4 = N3.frac (3322519433977824062663375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanH4_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 4 2 = q11EdgeS000G033082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH4 = N3.frac (3322519433977824062663375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_460fe931ad4fcd93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225174440267351975401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-225174440267351975401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH5) = N3.frac (-225174440267351975401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-225174440267351975401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322519433977824062663375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH5)) = N3.frac (3322519433977824062663375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322519433977824062663375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322519433977824062663375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH5)) = q11EdgeS000G033082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 4 1 q11EdgeS000G033082P00AtanH5 q11EdgeS000G033082P00AtanH4 q11EdgeS000G033082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ca5c444bbe87bf1 : q11EdgeS000G033082P00AtanH3 = N3.frac (9037804355808198316907323364176391392512277141039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanH3_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 3 3 = q11EdgeS000G033082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH3 = N3.frac (9037804355808198316907323364176391392512277141039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ca5c444bbe87bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH4 = N3.frac (3322519433977824062663375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_460fe931ad4fcd93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-225174440267351975401 : Int) * (3322519433977824062663375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-748146453823355639710934036515684515543638375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH4) = N3.frac (-748146453823355639710934036515684515543638375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-748146453823355639710934036515684515543638375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037804355808198316907323364176391392512277141039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH4)) = N3.frac (9037804355808198316907323364176391392512277141039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037804355808198316907323364176391392512277141039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037804355808198316907323364176391392512277141039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH4)) = q11EdgeS000G033082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 3 2 q11EdgeS000G033082P00AtanH4 q11EdgeS000G033082P00AtanH3 q11EdgeS000G033082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e50bdba3b1cbb82a : q11EdgeS000G033082P00AtanH2 = N3.frac (19121465460618118085512985084440298197637045014083540789425709381693740317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanH2_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 2 4 = q11EdgeS000G033082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH2 = N3.frac (19121465460618118085512985084440298197637045014083540789425709381693740317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e50bdba3b1cbb82a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH3 = N3.frac (9037804355808198316907323364176391392512277141039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ca5c444bbe87bf1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-225174440267351975401 : Int) * (9037804355808198316907323364176391392512277141039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2035082537064946651231633158323271311485811354554148296961553335581639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH3) = N3.frac (-2035082537064946651231633158323271311485811354554148296961553335581639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2035082537064946651231633158323271311485811354554148296961553335581639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121465460618118085512985084440298197637045014083540789425709381693740317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH3)) = N3.frac (19121465460618118085512985084440298197637045014083540789425709381693740317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121465460618118085512985084440298197637045014083540789425709381693740317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121465460618118085512985084440298197637045014083540789425709381693740317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH3)) = q11EdgeS000G033082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 2 3 q11EdgeS000G033082P00AtanH3 q11EdgeS000G033082P00AtanH2 q11EdgeS000G033082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b073300ce26db6d : q11EdgeS000G033082P00AtanH1 = N3.frac (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanH1_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 1 5 = q11EdgeS000G033082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH1 = N3.frac (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b073300ce26db6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH2 = N3.frac (19121465460618118085512985084440298197637045014083540789425709381693740317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e50bdba3b1cbb82a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-225174440267351975401 : Int) * (19121465460618118085512985084440298197637045014083540789425709381693740317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4305665282186188357217504769770177662847293445888817305407684527319156602917457260946265942117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH2) = N3.frac (-4305665282186188357217504769770177662847293445888817305407684527319156602917457260946265942117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4305665282186188357217504769770177662847293445888817305407684527319156602917457260946265942117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH2)) = N3.frac (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH2)) = q11EdgeS000G033082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 1 4 q11EdgeS000G033082P00AtanH2 q11EdgeS000G033082P00AtanH1 q11EdgeS000G033082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2593e6f63facff26 : q11EdgeS000G033082P00AtanH0 = N3.frac (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanH0_exact : hsum (-q11EdgeS000G033082P00AtanDown ^ 2) 0 6 = q11EdgeS000G033082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge8 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (-225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P00AtanH0 = N3.frac (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2593e6f63facff26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P00AtanH1 = N3.frac (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b073300ce26db6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-225174440267351975401 : Int) * (9632667094439107347448446833612388776892323500780415672104096444514336246821456899287964712228763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2169030421272065687140095816075878337874609588835634611739643433670436010894851722933356662193290536576860289460658963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH1) = N3.frac (-2169030421272065687140095816075878337874609588835634611739643433670436010894851722933356662193290536576860289460658963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2169030421272065687140095816075878337874609588835634611739643433670436010894851722933356662193290536576860289460658963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH1)) = N3.frac (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P00AtanDown ^ 2)) * q11EdgeS000G033082P00AtanH1)) = q11EdgeS000G033082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P00AtanDown ^ 2) 0 5 q11EdgeS000G033082P00AtanH1 q11EdgeS000G033082P00AtanH0 q11EdgeS000G033082P00AtanH1_exact hBridge33
theorem q11EdgeS000G033082P00AtanP0_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f078f45949959d7 : q11EdgeS000G033082P00AtanP1 = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP1_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP1 = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f078f45949959d7
  have hBridge2 : q11EdgeS000G033082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP0 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225174440267351975401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (225174440267351975401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP0 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 0 q11EdgeS000G033082P00AtanP0 q11EdgeS000G033082P00AtanP1 q11EdgeS000G033082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a7dc60cc156af9b : q11EdgeS000G033082P00AtanP2 = N3.frac (50703528549715262759104979630816909110801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP2_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP2 = N3.frac (50703528549715262759104979630816909110801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a7dc60cc156af9b
  have hBridge2 : q11EdgeS000G033082P00AtanP1 = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f078f45949959d7
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225174440267351975401 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (50703528549715262759104979630816909110801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP1 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (50703528549715262759104979630816909110801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50703528549715262759104979630816909110801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (50703528549715262759104979630816909110801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP1 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 1 q11EdgeS000G033082P00AtanP1 q11EdgeS000G033082P00AtanP2 q11EdgeS000G033082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3555eab737be206f : q11EdgeS000G033082P00AtanP3 = N3.frac (11417138660761834968801694824307090154590281472565721735406201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP3_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP3 = N3.frac (11417138660761834968801694824307090154590281472565721735406201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3555eab737be206f
  have hBridge2 : q11EdgeS000G033082P00AtanP2 = N3.frac (50703528549715262759104979630816909110801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a7dc60cc156af9b
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50703528549715262759104979630816909110801 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11417138660761834968801694824307090154590281472565721735406201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP2 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (11417138660761834968801694824307090154590281472565721735406201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11417138660761834968801694824307090154590281472565721735406201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11417138660761834968801694824307090154590281472565721735406201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP2 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 2 q11EdgeS000G033082P00AtanP2 q11EdgeS000G033082P00AtanP3 q11EdgeS000G033082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fac157e6074bb8ec : q11EdgeS000G033082P00AtanP4 = N3.frac (2570847807391790736854143289612939730704638243907271974452976376462569680494861601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP4_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP4 = N3.frac (2570847807391790736854143289612939730704638243907271974452976376462569680494861601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fac157e6074bb8ec
  have hBridge2 : q11EdgeS000G033082P00AtanP3 = N3.frac (11417138660761834968801694824307090154590281472565721735406201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3555eab737be206f
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11417138660761834968801694824307090154590281472565721735406201 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2570847807391790736854143289612939730704638243907271974452976376462569680494861601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP3 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (2570847807391790736854143289612939730704638243907271974452976376462569680494861601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2570847807391790736854143289612939730704638243907271974452976376462569680494861601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2570847807391790736854143289612939730704638243907271974452976376462569680494861601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP3 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 3 q11EdgeS000G033082P00AtanP3 q11EdgeS000G033082P00AtanP4 q11EdgeS000G033082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e8c173a036b0622 : q11EdgeS000G033082P00AtanP5 = N3.frac (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP5_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP5 = N3.frac (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e8c173a036b0622
  have hBridge2 : q11EdgeS000G033082P00AtanP4 = N3.frac (2570847807391790736854143289612939730704638243907271974452976376462569680494861601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fac157e6074bb8ec
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2570847807391790736854143289612939730704638243907271974452976376462569680494861601 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP4 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP4 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 4 q11EdgeS000G033082P00AtanP4 q11EdgeS000G033082P00AtanP5 q11EdgeS000G033082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e5a136fd2100226 : q11EdgeS000G033082P00AtanP6 = N3.frac (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanP6_exact : (q11EdgeS000G033082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P00AtanP6 = N3.frac (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e5a136fd2100226
  have hBridge2 : q11EdgeS000G033082P00AtanP5 = N3.frac (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e8c173a036b0622
  have hBridge3 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15005813549 : Int) * (15005813549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (225174440267351975401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P00AtanDown ^ 2) = (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanDown) := pow_two q11EdgeS000G033082P00AtanDown
  have hBridge10 : (q11EdgeS000G033082P00AtanDown ^ 2) = N3.frac (225174440267351975401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (578889216041995579529843899967120101504695603669045386956844076942157149397664428499589108257451477001 : Int) * (225174440267351975401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P00AtanP5 * (q11EdgeS000G033082P00AtanDown ^ 2)) = N3.frac (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P00AtanP5 * (q11EdgeS000G033082P00AtanDown ^ 2)) = q11EdgeS000G033082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P00AtanDown ^ 2) 5 q11EdgeS000G033082P00AtanP5 q11EdgeS000G033082P00AtanP6 q11EdgeS000G033082P00AtanP5_exact hBridge19
def q11EdgeS000G033082P00AtanSeries : QI := ⟨((515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Rat) / (45045 * 2 ^ 507)), ((515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G033082P00AtanShifted : QI := ⟨((515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Rat) / (45045 * 2 ^ 507)), ((515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G033082P00AtanPositive : QI := ⟨((555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G033082P00AtanValue : QI := ⟨((848552324517 : Rat) / 549755813888), ((424276162259 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3ce468069b7f25ae : q11EdgeS000G033082P00AtanSeries.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e6067345d1e1feb : q11EdgeS000G033082P00AtanSeries.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanSeries_exact : atser q11EdgeS000G033082P00AtanRatio = q11EdgeS000G033082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P00AtanRatio q11EdgeS000G033082P00AtanDown q11EdgeS000G033082P00AtanUp q11EdgeS000G033082P00AtanH0 q11EdgeS000G033082P00AtanP6 q11EdgeS000G033082P00AtanSeries
    q11EdgeS000G033082P00AtanDown_exact q11EdgeS000G033082P00AtanUp_exact q11EdgeS000G033082P00AtanH0_exact q11EdgeS000G033082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00AtanDown = N3.frac (15005813549) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P00AtanUp = N3.frac (30011627099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P00AtanH0 = N3.frac (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2593e6f63facff26
  have hBridge7 : q11EdgeS000G033082P00AtanP6 = N3.frac (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e5a136fd2100226
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15005813549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15005813549 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15005813549 : Int) * (8735619863691167644427859836791771919076608371029581818472473901891860824036326573464294328021085601968700962840978857197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (131085082909490456590385993492002899754997501462962517931438307360557781886146614164279251695142656683710753982128506067749278762153 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) = N3.frac (131085082909490456590385993492002899754997501462962517931438307360557781886146614164279251695142656683710753982128506067749278762153) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15005813549 : Int) * (130351055199062546550271840223925852758442388012935242460710136831605852414847574500955679937045882770326747694122469252401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) = N3.frac (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat)) = N3.frac (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((131085082909490456590385993492002899754997501462962517931438307360557781886146614164279251695142656683710753982128506067749278762153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) - ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat))) = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((131085082909490456590385993492002899754997501462962517931438307360557781886146614164279251695142656683710753982128506067749278762153 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1956023630232539653122512389665349755294013810180418848576524271429355031594414102216227655447830574709634765705567456773014826581149 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (515034459210723950658070730393316075023874076249393390820230111609616984071920092864506723596048603743141993419138720794263934497968435077840701849087191301 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) + ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat))) = N3.frac (515034459210723950658070730393316075023874076249393390820230111609616984071920092864506723596048603743141993419138720794263934497968435077840701849087191301) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30011627099 : Int) * 549755813888 - (15005813549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082P00AtanUp - q11EdgeS000G033082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((515034459210723950658070730393316075023874076249393390820230111609616984071920092864506723596048603743141993419138720794263934497968435077840701849087191301 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) + ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P00AtanUp - q11EdgeS000G033082P00AtanDown)) = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P00AtanSeries.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ce468069b7f25ae
  have hBridge52 : q11EdgeS000G033082P00AtanSeries.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e6067345d1e1feb
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) - ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat))) = q11EdgeS000G033082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanH0) + ((q11EdgeS000G033082P00AtanDown * q11EdgeS000G033082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P00AtanUp - q11EdgeS000G033082P00AtanDown)) = q11EdgeS000G033082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a11e324962a9058c : q11EdgeS000G033082P00AtanShifted.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81aaccc18ee8a4b2 : q11EdgeS000G033082P00AtanShifted.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanShifted_exact : atanS q11EdgeS000G033082P00AtanReduced = q11EdgeS000G033082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P00AtanReduced q11EdgeS000G033082P00AtanRatio q11EdgeS000G033082P00AtanIndex q11EdgeS000G033082P00AtanSeries q11EdgeS000G033082P00AtanShifted
    q11EdgeS000G033082P00AtanIndex_exact q11EdgeS000G033082P00AtanRatio_exact q11EdgeS000G033082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00AtanSeries.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ce468069b7f25ae
  have hBridge5 : q11EdgeS000G033082P00AtanSeries.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e6067345d1e1feb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P00AtanSeries.lo) = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P00AtanSeries.hi) = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P00AtanShifted.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a11e324962a9058c
  have hBridge17 : q11EdgeS000G033082P00AtanShifted.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81aaccc18ee8a4b2
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P00AtanSeries.lo) = q11EdgeS000G033082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P00AtanSeries.hi) = q11EdgeS000G033082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_100f6f41523d9273 : q11EdgeS000G033082P00AtanPositive.lo = N3.frac (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fd66ddbaf71e2a9 : q11EdgeS000G033082P00AtanPositive.hi = N3.frac (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P00AtanPositive_exact : atanP q11EdgeS000G033082P00AtanMagnitude = q11EdgeS000G033082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P00AtanMagnitude q11EdgeS000G033082P00AtanReduced q11EdgeS000G033082P00AtanShifted q11EdgeS000G033082P00AtanPositive
    q11EdgeS000G033082P00AtanReduced_exact q11EdgeS000G033082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00AtanMagnitude = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (2695169594145819315111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621603819320819315110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P00AtanShifted.lo = N3.frac (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a11e324962a9058c
  have hBridge24 : q11EdgeS000G033082P00AtanShifted.hi = N3.frac (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81aaccc18ee8a4b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (515034459227889375883776769219315104225050001083676301383748620580619269868590609218893484137835614047401636466122900983761463956992538357195382123943373061 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P00AtanShifted.hi) = N3.frac (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (515034459210723950644515486635804575227735065389012517016042595905066681451284779663501293227099314014783535766885254911526165571628852602403709100879828731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P00AtanShifted.lo) = N3.frac (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P00AtanPositive.lo = N3.frac (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_100f6f41523d9273
  have hBridge46 : q11EdgeS000G033082P00AtanPositive.hi = N3.frac (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd66ddbaf71e2a9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P00AtanShifted.hi) = q11EdgeS000G033082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P00AtanShifted.lo) = q11EdgeS000G033082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P00AtanValue_exact : atanI q11EdgeS000G033082P00AtanArgument = q11EdgeS000G033082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P00AtanArgument q11EdgeS000G033082P00AtanMagnitude q11EdgeS000G033082P00AtanPositive q11EdgeS000G033082P00AtanValue
    q11EdgeS000G033082P00AtanMagnitude_exact q11EdgeS000G033082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00AtanArgument = N3.frac (2695169594145819315111) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (2695169594145819315111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695169594145819315111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P00AtanPositive.lo = N3.frac (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_100f6f41523d9273
  have hBridge10 : q11EdgeS000G033082P00AtanPositive.hi = N3.frac (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd66ddbaf71e2a9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697104649034 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216624012044024730081236083929209011649366957842456377086201176066140994105053079453137683471961070789380580188466745718528653893345117545616336017910865742201263275114496 rfl
  have hInt13 : (555639704765349325074799024094550989544765930190070909361126189376074422597652959940340464189873126904593366638395863721109999310139933467176388664411234959462369866507471 : Int) * 1099511627776 < ((1697104649034 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 143361046385373977278979076943835919531293786698583304169352680564450673031295956984159438864026118563309094339184483281984508511707146932135576885564334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P00AtanPositive.lo) = N3.frac (1697104649034) 1099511627776 := root129_rdn_cert (1697104649034 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697104649036 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216624014307337583490496865646636418253638348264621910242205168344357959327884355799508559950333506299776595762914320531064968170427343380964316113356607210190240871350271 rfl
  have hInt17 : (555639704765676729580216451267029223334964278785243167257685507058197967188037667195665057026263190797729141585312113412842535252689453760028832273049494182432489294306097 : Int) * 1099511627776 ≤ (1697104649036 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143361044122061123869718295226408512927022396276417771013348688286233707808464680637788562385653683052913078764736908469448194234624921096787596790118592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G033082P00AtanPositive.hi) = N3.frac (1697104649036) 1099511627776 := root129_rup_cert (1697104649036 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P00AtanValue.lo = N3.frac (848552324517) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G033082P00AtanValue.hi = N3.frac (424276162259) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697104649034 : Int) * 549755813888 = (848552324517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P00AtanPositive.lo) = q11EdgeS000G033082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697104649036 : Int) * 274877906944 = (424276162259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P00AtanPositive.hi) = q11EdgeS000G033082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P00 : EV := ⟨⟨((-449755014615 : Rat) / 1099511627776), ((-112438753653 : Rat) / 274877906944)⟩, ⟨((211114395847 : Rat) / 274877906944), ((844457583389 : Rat) / 1099511627776)⟩, ⟨((848552324517 : Rat) / 549755813888), ((424276162259 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G033082P00AtU_exact : edge q11EdgeS000G033082P00U q11EdgeS000G033082Y = q11EdgeS000G033082P00 := by
  refine q11Edge082_exact q11EdgeS000G033082P00U q11EdgeS000G033082Y q11EdgeS000G033082P00LogArgument q11EdgeS000G033082P00AtanArgument q11EdgeS000G033082P00LogValue q11EdgeS000G033082P00AtanValue q11EdgeS000G033082P00
    q11EdgeS000G033082P00LogArgument_exact q11EdgeS000G033082P00AtanArgument_exact q11EdgeS000G033082P00LogValue_exact q11EdgeS000G033082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P00U = N3.frac (2695169594145819315111) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (2695169594145819315111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695169594145819315111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P00LogValue.lo = N3.frac (211114395847) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G033082P00LogValue.hi = N3.frac (844457583389) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (211114395847 : Int) * (274877906944 : Int) = (211114395847 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) = N3.frac (211114395847) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844457583389 : Int) * (1099511627776 : Int) = (844457583389 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) = N3.frac (844457583389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P00AtanValue.lo = N3.frac (848552324517) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G033082P00AtanValue.hi = N3.frac (424276162259) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((211114395847 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63763511097 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) - (1 : Rat)) = N3.frac (-63763511097) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695169594145819315111 : Int) * (-63763511097 : Int) * (343824323384245954858272686080000 : Int) = (-171853476324613936135237188286767 : Int) * 1250825601834534445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) - (1 : Rat))) = N3.frac (-171853476324613936135237188286767) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (848552324517 : Int) * (2148902021151537217864204288 : Int) = (195076278852024840264140625 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.lo) = N3.frac (195076278852024840264140625) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-171853476324613936135237188286767 : Int) * 2148902021151537217864204288 + (195076278852024840264140625 : Int) * 343824323384245954858272686080000) * (343824323384245954858272686080000 : Int) = (-140641271708289961692974688286767 : Int) * 343824323384245954858272686080000 * 2148902021151537217864204288 := rfl
  have hBridge57 : ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.lo)) = N3.frac (-140641271708289961692974688286767) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844457583389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255054044387 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255054044387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695169594145819315111 : Int) * (-255054044387 : Int) * (1375297293536983819433090744320000 : Int) = (-687413905295760574946802933831957 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) - (1 : Rat))) = N3.frac (-687413905295760574946802933831957) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074451010575768608932102144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (424276162259 : Int) * (1074451010575768608932102144 : Int) = (97538139426127366655234375 : Int) * 250165120366906889 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.hi) = N3.frac (97538139426127366655234375) (1074451010575768608932102144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074451010575768608932102144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-687413905295760574946802933831957 : Int) * 1074451010575768608932102144 + (97538139426127366655234375 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (-562565086830317545628102933831957 : Int) * 1375297293536983819433090744320000 * 1074451010575768608932102144 := rfl
  have hBridge77 : ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.hi)) = N3.frac (-562565086830317545628102933831957) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343824323384245954858272686080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-449755014615 : Int) * 343824323384245954858272686080000 ≤ (-140641271708289961692974688286767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205433673593777919816322208759808 rfl
  have hInt80 : (-140641271708289961692974688286767 : Int) * 1099511627776 < ((-449755014615 : Int)+1) * 343824323384245954858272686080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138390649790468035041950477320191 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.lo))) = N3.frac (-449755014615) 1099511627776 := root129_rdn_cert (-449755014615 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-449755014612 : Int)-1) * 1375297293536983819433090744320000 < (-562565086830317545628102933831957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196283264545671978940384430522367 rfl
  have hInt84 : (-562565086830317545628102933831957 : Int) * 1099511627776 ≤ (-449755014612 : Int) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179014028991311840492706313797632 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.hi))) = N3.frac (-449755014612) 1099511627776 := root129_rup_cert (-449755014612 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P00.g.lo = N3.frac (-449755014615) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-449755014615 : Int) * 1099511627776 = (-449755014615 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.lo))) = q11EdgeS000G033082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P00.g.hi = N3.frac (-112438753653) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-449755014612 : Int) * 274877906944 = (-112438753653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P00AtanValue.hi))) = q11EdgeS000G033082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P00.l.lo = N3.frac (211114395847) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211114395847 : Int) * 274877906944 = (211114395847 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.lo) = q11EdgeS000G033082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P00.l.hi = N3.frac (844457583389) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844457583389 : Int) * 1099511627776 = (844457583389 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P00LogValue.hi) = q11EdgeS000G033082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P00.a.lo = N3.frac (848552324517) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848552324517 : Int) * 549755813888 = (848552324517 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G033082P00AtanValue.lo = q11EdgeS000G033082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P00.a.hi = N3.frac (424276162259) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424276162259 : Int) * 274877906944 = (424276162259 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G033082P00AtanValue.hi = q11EdgeS000G033082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P00_exact : edge (q11EdgeS000G033082X - pinnedEdge 0) q11EdgeS000G033082Y = q11EdgeS000G033082P00 := by
  rw [q11EdgeS000G033082P00U_exact]
  exact q11EdgeS000G033082P00AtU_exact

end Li2Lean.P0.Q11Data
end
