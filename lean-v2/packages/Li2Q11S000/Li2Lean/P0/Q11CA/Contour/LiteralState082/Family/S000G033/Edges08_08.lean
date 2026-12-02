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
def q11EdgeS000G033082P08U : Rat := ((1444343992311284870111 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082P08LogArgument : Rat := ((2091541491351303531768169716584022141152321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082P08AtanArgument : Rat := ((1444343992311284870111 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082P08U_exact : q11EdgeS000G033082X - pinnedEdge 8 = q11EdgeS000G033082P08U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (40 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (1444343992311284870111 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 8) = N3.frac (1444343992311284870111) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P08U = N3.frac (1444343992311284870111) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1444343992311284870111 : Int) * 1250825601834534445000 = (1444343992311284870111 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 8) = q11EdgeS000G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P08LogArgument_exact : q11EdgeS000G033082P08U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P08LogArgument := by
  have hBridge1 : q11EdgeS000G033082P08U = N3.frac (1444343992311284870111) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1444343992311284870111 : Int) * (1444343992311284870111 : Int) * (1564564686204725299141100629891458025000000 : Int) = (2086129568125700927987544716584022141152321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082P08U * q11EdgeS000G033082P08U) = N3.frac (2086129568125700927987544716584022141152321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08U ^ 2) = (q11EdgeS000G033082P08U * q11EdgeS000G033082P08U) := pow_two q11EdgeS000G033082P08U
  have hBridge8 : (q11EdgeS000G033082P08U ^ 2) = N3.frac (2086129568125700927987544716584022141152321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2086129568125700927987544716584022141152321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P08U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P08LogArgument = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 = (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P08U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P08AtanArgument_exact : q11EdgeS000G033082P08U / q11EdgeS000G033082Y = q11EdgeS000G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P08U = N3.frac (1444343992311284870111) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1444343992311284870111 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (1444343992311284870111 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P08U / q11EdgeS000G033082Y) = N3.frac (1444343992311284870111) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P08AtanArgument = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1444343992311284870111 : Int) * 73565774825000000000 = (1444343992311284870111 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P08U / q11EdgeS000G033082Y) = q11EdgeS000G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P08LogK : Int := 1
def q11EdgeS000G033082P08LogDown : Rat := ((22966394123 : Rat) / 34359738368)
def q11EdgeS000G033082P08LogUp : Rat := ((734924611937 : Rat) / 1099511627776)
def q11EdgeS000G033082P08LogY : Rat := ((-11393344245 : Rat) / 57326132491)
theorem q11EdgeS000G033082P08LogK_exact : logRed q11EdgeS000G033082P08LogArgument = q11EdgeS000G033082P08LogK := by
  have hBridge1 : q11EdgeS000G033082P08LogArgument = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (711957148072438665719694442798702913622081 : Int) * 2091541491351303531768169716584022141152321 + (-951758612723028146367750044850655407684050 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P08LogArgument.num = (2091541491351303531768169716584022141152321 : Int) ∧ q11EdgeS000G033082P08LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (711957148072438665719694442798702913622081) (-951758612723028146367750044850655407684050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2091541491351303531768169716584022141152321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2091541491351303531768169716584022141152321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2091541491351303531768169716584022141152321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2091541491351303531768169716584022141152321 : Int) * 1 * (1564564686204725299141100629891458025000000 : Int) = (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P08LogArgument / pow2z (0 : Int)) = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt41 : (4 : Int) * 1564564686204725299141100629891458025000000 < (2091541491351303531768169716584022141152321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16365729235009398740106630186234323456962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2091541491351303531768169716584022141152321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G033082P08LogDown_exact : rdn (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK) = q11EdgeS000G033082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogArgument = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2091541491351303531768169716584022141152321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK) = N3.frac (2091541491351303531768169716584022141152321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129129372409450598282201259782916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734924611936 : Int) * 3129129372409450598282201259782916050000000 ≤ (2091541491351303531768169716584022141152321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159665832368223483716865042897326270468096 rfl
  have hInt18 : (2091541491351303531768169716584022141152321 : Int) * 1099511627776 < ((734924611936 : Int)+1) * 3129129372409450598282201259782916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969463540041227114565336216885589779531903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK)) = N3.frac (734924611936) 1099511627776 := root129_rdn_cert (734924611936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P08LogDown = N3.frac (22966394123) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734924611936 : Int) * 34359738368 = (22966394123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK)) = q11EdgeS000G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P08LogUp_exact : rup (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK) = q11EdgeS000G033082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogArgument = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3129129372409450598282201259782916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2091541491351303531768169716584022141152321 : Int) * 1 * (3129129372409450598282201259782916050000000 : Int) = (2091541491351303531768169716584022141152321 : Int) * 1564564686204725299141100629891458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK) = N3.frac (2091541491351303531768169716584022141152321) (3129129372409450598282201259782916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3129129372409450598282201259782916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734924611937 : Int)-1) * 3129129372409450598282201259782916050000000 < (2091541491351303531768169716584022141152321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159665832368223483716865042897326270468095 rfl
  have hInt18 : (2091541491351303531768169716584022141152321 : Int) * 1099511627776 ≤ (734924611937 : Int) * 3129129372409450598282201259782916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1969463540041227114565336216885589779531904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK)) = N3.frac (734924611937) 1099511627776 := root129_rup_cert (734924611937 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P08LogUp = N3.frac (734924611937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734924611937 : Int) * 1099511627776 = (734924611937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P08LogArgument / pow2z q11EdgeS000G033082P08LogK)) = q11EdgeS000G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P08LogY_exact : logCoordinate q11EdgeS000G033082P08LogDown = q11EdgeS000G033082P08LogY := by
  have hBridge1 : q11EdgeS000G033082P08LogDown = N3.frac (22966394123) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((22966394123 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-11393344245 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P08LogDown - (1 : Rat)) = N3.frac (-11393344245) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((22966394123 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57326132491 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P08LogDown + (1 : Rat)) = N3.frac (57326132491) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11393344245 : Int) * 34359738368 * (57326132491 : Int) = (-11393344245 : Int) * 34359738368 * (57326132491 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P08LogDown - (1 : Rat)) / (q11EdgeS000G033082P08LogDown + (1 : Rat))) = N3.frac (-11393344245) (57326132491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P08LogDown = ((q11EdgeS000G033082P08LogDown - (1 : Rat)) / (q11EdgeS000G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P08LogDown = N3.frac (-11393344245) (57326132491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt23 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11393344245 : Int) * 57326132491 = (-11393344245 : Int) * 57326132491 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P08LogDown = q11EdgeS000G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P08LogH0 : Rat := ((29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852 : Rat) / 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877)
def q11EdgeS000G033082P08LogH1 : Rat := ((9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997 : Rat) / 26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551)
def q11EdgeS000G033082P08LogH2 : Rat := ((2812341178351108556842579842453567861099973864121854307610645844832 : Rat) / 13663960187735779493563506228799575073877165531131679444144185679785)
def q11EdgeS000G033082P08LogH3 : Rat := ((122564034875363802297464119835815014136308871 : Rat) / 831574756821428554745256160692951768805515197)
def q11EdgeS000G033082P08LogH4 : Rat := ((37317414767898216096116 : Rat) / 325342261171192900643019)
def q11EdgeS000G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P08LogP1 : Rat := ((129808293085074620025 : Rat) / 3286285466375685865081)
def q11EdgeS000G033082P08LogP2 : Rat := ((16850192953660631413375425622398131000625 : Rat) / 10799672166512059152535794294713659335136561)
def q11EdgeS000G033082P08LogP3 : Rat := ((2187294785468838427953052018486456989079683307273344912515625 : Rat) / 35490805682430596087177938256622272919161468912030336218556326441)
def q11EdgeS000G033082P08LogP4 : Rat := ((283929002575594393781814487396155664382147935052207019307502754321158663750390625 : Rat) / 116632918904135273510234936502337091172042871771503782095473859835793426289912518906721)
def q11EdgeS000G033082P08LogP5 : Rat := ((36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625 : Rat) / 383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401)
def q11EdgeS000G033082P08LogP6 : Rat := ((4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625 : Rat) / 1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481)
theorem q11EdgeS000G033082P08LogH6_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 6 0 = q11EdgeS000G033082P08LogH6 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P08LogH5_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 5 1 = q11EdgeS000G033082P08LogH5 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3286285466375685865081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH6)) = q11EdgeS000G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 5 0 q11EdgeS000G033082P08LogH6 q11EdgeS000G033082P08LogH5 q11EdgeS000G033082P08LogH6_exact hBridge32
theorem q11EdgeS000G033082P08LogH4_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 4 2 = q11EdgeS000G033082P08LogH4 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH4 = N3.frac (37317414767898216096116) (325342261171192900643019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36149140130132544515891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (1 : Int) * (36149140130132544515891 : Int) = (129808293085074620025 : Int) * 3286285466375685865081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH5) = N3.frac (129808293085074620025) (36149140130132544515891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36149140130132544515891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325342261171192900643019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36149140130132544515891 + (129808293085074620025 : Int) * 9) * (325342261171192900643019 : Int) = (37317414767898216096116 : Int) * 9 * 36149140130132544515891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH5)) = N3.frac (37317414767898216096116) (325342261171192900643019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325342261171192900643019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325342261171192900643019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37317414767898216096116 : Int) * 325342261171192900643019 = (37317414767898216096116 : Int) * 325342261171192900643019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH5)) = q11EdgeS000G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 4 1 q11EdgeS000G033082P08LogH5 q11EdgeS000G033082P08LogH4 q11EdgeS000G033082P08LogH5_exact hBridge32
theorem q11EdgeS000G033082P08LogH3_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 3 3 = q11EdgeS000G033082P08LogH3 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH3 = N3.frac (122564034875363802297464119835815014136308871) (831574756821428554745256160692951768805515197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH4 = N3.frac (37317414767898216096116) (325342261171192900643019) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325342261171192900643019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118796393831632650677893737241850252686502171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (37317414767898216096116 : Int) * (118796393831632650677893737241850252686502171 : Int) = (538234434818735945652911799137823064258100 : Int) * 3286285466375685865081 * 325342261171192900643019 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH4) = N3.frac (538234434818735945652911799137823064258100) (118796393831632650677893737241850252686502171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118796393831632650677893737241850252686502171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (831574756821428554745256160692951768805515197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118796393831632650677893737241850252686502171 + (538234434818735945652911799137823064258100 : Int) * 7) * (831574756821428554745256160692951768805515197 : Int) = (122564034875363802297464119835815014136308871 : Int) * 7 * 118796393831632650677893737241850252686502171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH4)) = N3.frac (122564034875363802297464119835815014136308871) (831574756821428554745256160692951768805515197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (831574756821428554745256160692951768805515197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (831574756821428554745256160692951768805515197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122564034875363802297464119835815014136308871 : Int) * 831574756821428554745256160692951768805515197 = (122564034875363802297464119835815014136308871 : Int) * 831574756821428554745256160692951768805515197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH4)) = q11EdgeS000G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 3 2 q11EdgeS000G033082P08LogH4 q11EdgeS000G033082P08LogH3 q11EdgeS000G033082P08LogH4_exact hBridge32
theorem q11EdgeS000G033082P08LogH2_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 2 4 = q11EdgeS000G033082P08LogH2 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH2 = N3.frac (2812341178351108556842579842453567861099973864121854307610645844832) (13663960187735779493563506228799575073877165531131679444144185679785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH3 = N3.frac (122564034875363802297464119835815014136308871) (831574756821428554745256160692951768805515197) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (831574756821428554745256160692951768805515197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2732792037547155898712701245759915014775433106226335888828837135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (122564034875363802297464119835815014136308871 : Int) * (2732792037547155898712701245759915014775433106226335888828837135957 : Int) = (15909828160790531625975719338730569264908151579103683756361741775 : Int) * 3286285466375685865081 * 831574756821428554745256160692951768805515197 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH3) = N3.frac (15909828160790531625975719338730569264908151579103683756361741775) (2732792037547155898712701245759915014775433106226335888828837135957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2732792037547155898712701245759915014775433106226335888828837135957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13663960187735779493563506228799575073877165531131679444144185679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2732792037547155898712701245759915014775433106226335888828837135957 + (15909828160790531625975719338730569264908151579103683756361741775 : Int) * 5) * (13663960187735779493563506228799575073877165531131679444144185679785 : Int) = (2812341178351108556842579842453567861099973864121854307610645844832 : Int) * 5 * 2732792037547155898712701245759915014775433106226335888828837135957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH3)) = N3.frac (2812341178351108556842579842453567861099973864121854307610645844832) (13663960187735779493563506228799575073877165531131679444144185679785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13663960187735779493563506228799575073877165531131679444144185679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13663960187735779493563506228799575073877165531131679444144185679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2812341178351108556842579842453567861099973864121854307610645844832 : Int) * 13663960187735779493563506228799575073877165531131679444144185679785 = (2812341178351108556842579842453567861099973864121854307610645844832 : Int) * 13663960187735779493563506228799575073877165531131679444144185679785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH3)) = q11EdgeS000G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 2 3 q11EdgeS000G033082P08LogH3 q11EdgeS000G033082P08LogH2 q11EdgeS000G033082P08LogH3_exact hBridge32
theorem q11EdgeS000G033082P08LogH1_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 1 5 = q11EdgeS000G033082P08LogH1 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH1 = N3.frac (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997) (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH2 = N3.frac (2812341178351108556842579842453567861099973864121854307610645844832) (13663960187735779493563506228799575073877165531131679444144185679785) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13663960187735779493563506228799575073877165531131679444144185679785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (2812341178351108556842579842453567861099973864121854307610645844832 : Int) * (8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517 : Int) = (73013041586924962710062015115203033929302071826980821338646516252713990533985501992160 : Int) * 3286285466375685865081 * 13663960187735779493563506228799575073877165531131679444144185679785 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH2) = N3.frac (73013041586924962710062015115203033929302071826980821338646516252713990533985501992160) (8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517 + (73013041586924962710062015115203033929302071826980821338646516252713990533985501992160 : Int) * 3) * (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 : Int) = (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997 : Int) * 3 * 8980734755618416060288090110679956020247301126405791221351487207356093824323263955817517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH2)) = N3.frac (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997) (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997 : Int) * 26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 = (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997 : Int) * 26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH2)) = q11EdgeS000G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 1 4 q11EdgeS000G033082P08LogH2 q11EdgeS000G033082P08LogH1 q11EdgeS000G033082P08LogH2_exact hBridge32
theorem q11EdgeS000G033082P08LogH0_exact : hsum (q11EdgeS000G033082P08LogY ^ 2) 0 6 = q11EdgeS000G033082P08LogH0 := by
  have hBridge1 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt2 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge6 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge8 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P08LogH0 = N3.frac (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852) (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P08LogH1 = N3.frac (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997) (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551) := rfl
  have hInt19 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129808293085074620025 : Int) * (9199773880379190948418276156025565122035207341886733685367426756114235795925220461793997 : Int) * (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) = (398068981393558745641468983556628163863706505964807439442082959961572665152328726541914014106200108200329975 : Int) * 3286285466375685865081 * 26942204266855248180864270332039868060741903379217373664054461622068281472969791867452551 := rfl
  have hBridge23 : ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH1) = N3.frac (398068981393558745641468983556628163863706505964807439442082959961572665152328726541914014106200108200329975) (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 + (398068981393558745641468983556628163863706505964807439442082959961572665152328726541914014106200108200329975 : Int) * 1) * (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) = (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852 : Int) * 1 * 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH1)) = N3.frac (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852) (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852 : Int) * 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 = (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852 : Int) * 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P08LogY ^ 2) * q11EdgeS000G033082P08LogH1)) = q11EdgeS000G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 0 5 q11EdgeS000G033082P08LogH1 q11EdgeS000G033082P08LogH0 q11EdgeS000G033082P08LogH1_exact hBridge32
theorem q11EdgeS000G033082P08LogP0_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P08LogP0 := by
  have hBridge1 : q11EdgeS000G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P08LogP1_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P08LogP1 := by
  have hBridge1 : q11EdgeS000G033082P08LogP1 = N3.frac (129808293085074620025) (3286285466375685865081) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129808293085074620025 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 1 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP0 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129808293085074620025 : Int) * 3286285466375685865081 = (129808293085074620025 : Int) * 3286285466375685865081 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP0 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 0 q11EdgeS000G033082P08LogP0 q11EdgeS000G033082P08LogP1 q11EdgeS000G033082P08LogP0_exact hBridge19
theorem q11EdgeS000G033082P08LogP2_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P08LogP2 := by
  have hBridge1 : q11EdgeS000G033082P08LogP2 = N3.frac (16850192953660631413375425622398131000625) (10799672166512059152535794294713659335136561) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP1 = N3.frac (129808293085074620025) (3286285466375685865081) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10799672166512059152535794294713659335136561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129808293085074620025 : Int) * (129808293085074620025 : Int) * (10799672166512059152535794294713659335136561 : Int) = (16850192953660631413375425622398131000625 : Int) * 3286285466375685865081 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP1 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (16850192953660631413375425622398131000625) (10799672166512059152535794294713659335136561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10799672166512059152535794294713659335136561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10799672166512059152535794294713659335136561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16850192953660631413375425622398131000625 : Int) * 10799672166512059152535794294713659335136561 = (16850192953660631413375425622398131000625 : Int) * 10799672166512059152535794294713659335136561 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP1 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 1 q11EdgeS000G033082P08LogP1 q11EdgeS000G033082P08LogP2 q11EdgeS000G033082P08LogP1_exact hBridge19
theorem q11EdgeS000G033082P08LogP3_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P08LogP3 := by
  have hBridge1 : q11EdgeS000G033082P08LogP3 = N3.frac (2187294785468838427953052018486456989079683307273344912515625) (35490805682430596087177938256622272919161468912030336218556326441) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP2 = N3.frac (16850192953660631413375425622398131000625) (10799672166512059152535794294713659335136561) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (10799672166512059152535794294713659335136561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35490805682430596087177938256622272919161468912030336218556326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16850192953660631413375425622398131000625 : Int) * (129808293085074620025 : Int) * (35490805682430596087177938256622272919161468912030336218556326441 : Int) = (2187294785468838427953052018486456989079683307273344912515625 : Int) * 10799672166512059152535794294713659335136561 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP2 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (2187294785468838427953052018486456989079683307273344912515625) (35490805682430596087177938256622272919161468912030336218556326441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35490805682430596087177938256622272919161468912030336218556326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35490805682430596087177938256622272919161468912030336218556326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2187294785468838427953052018486456989079683307273344912515625 : Int) * 35490805682430596087177938256622272919161468912030336218556326441 = (2187294785468838427953052018486456989079683307273344912515625 : Int) * 35490805682430596087177938256622272919161468912030336218556326441 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP2 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 2 q11EdgeS000G033082P08LogP2 q11EdgeS000G033082P08LogP3 q11EdgeS000G033082P08LogP2_exact hBridge19
theorem q11EdgeS000G033082P08LogP4_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P08LogP4 := by
  have hBridge1 : q11EdgeS000G033082P08LogP4 = N3.frac (283929002575594393781814487396155664382147935052207019307502754321158663750390625) (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP3 = N3.frac (2187294785468838427953052018486456989079683307273344912515625) (35490805682430596087177938256622272919161468912030336218556326441) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (35490805682430596087177938256622272919161468912030336218556326441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2187294785468838427953052018486456989079683307273344912515625 : Int) * (129808293085074620025 : Int) * (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 : Int) = (283929002575594393781814487396155664382147935052207019307502754321158663750390625 : Int) * 35490805682430596087177938256622272919161468912030336218556326441 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP3 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (283929002575594393781814487396155664382147935052207019307502754321158663750390625) (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283929002575594393781814487396155664382147935052207019307502754321158663750390625 : Int) * 116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 = (283929002575594393781814487396155664382147935052207019307502754321158663750390625 : Int) * 116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP3 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 3 q11EdgeS000G033082P08LogP3 q11EdgeS000G033082P08LogP4 q11EdgeS000G033082P08LogP3_exact hBridge19
theorem q11EdgeS000G033082P08LogP5_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P08LogP5 := by
  have hBridge1 : q11EdgeS000G033082P08LogP5 = N3.frac (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625) (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP4 = N3.frac (283929002575594393781814487396155664382147935052207019307502754321158663750390625) (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283929002575594393781814487396155664382147935052207019307502754321158663750390625 : Int) * (129808293085074620025 : Int) * (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 : Int) = (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625 : Int) * 116632918904135273510234936502337091172042871771503782095473859835793426289912518906721 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP4 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625) (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625 : Int) * 383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 = (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625 : Int) * 383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP4 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 4 q11EdgeS000G033082P08LogP4 q11EdgeS000G033082P08LogP5 q11EdgeS000G033082P08LogP4_exact hBridge19
theorem q11EdgeS000G033082P08LogP6_exact : (q11EdgeS000G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P08LogP6 := by
  have hBridge1 : q11EdgeS000G033082P08LogP6 = N3.frac (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625) (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481) := rfl
  have hBridge2 : q11EdgeS000G033082P08LogP5 = N3.frac (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625) (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401) := rfl
  have hBridge3 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hInt4 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge8 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge10 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge9.trans hBridge8
  have hInt11 : (383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36856339181685663725383092441073071825995617915664521026829865336451615379112685250754348867197265625 : Int) * (129808293085074620025 : Int) * (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 : Int) = (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625 : Int) * 383289066295633735670042052810002413378831009506836646547883723302090499361914007258346224986269247230109401 * 3286285466375685865081 := rfl
  have hBridge15 : (q11EdgeS000G033082P08LogP5 * (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625) (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625 : Int) * 1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 = (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625 : Int) * 1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 := rfl
  have hBridge19 : (q11EdgeS000G033082P08LogP5 * (q11EdgeS000G033082P08LogY ^ 2)) = q11EdgeS000G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08LogY ^ 2) 5 q11EdgeS000G033082P08LogP5 q11EdgeS000G033082P08LogP6 q11EdgeS000G033082P08LogP5_exact hBridge19
def q11EdgeS000G033082P08LogPositive : QI := ⟨((319181319307 : Rat) / 1099511627776), ((159590661383 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P08LogPositive_exact : logPos q11EdgeS000G033082P08LogArgument q11EdgeS000G033082P08LogK = q11EdgeS000G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P08LogArgument q11EdgeS000G033082P08LogK q11EdgeS000G033082P08LogDown q11EdgeS000G033082P08LogUp q11EdgeS000G033082P08LogY q11EdgeS000G033082P08LogH0 q11EdgeS000G033082P08LogP6 q11EdgeS000G033082P08LogPositive
    q11EdgeS000G033082P08LogDown_exact q11EdgeS000G033082P08LogUp_exact q11EdgeS000G033082P08LogY_exact q11EdgeS000G033082P08LogH0_exact q11EdgeS000G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08LogDown = N3.frac (22966394123) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G033082P08LogUp = N3.frac (734924611937) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P08LogY = N3.frac (-11393344245) (57326132491) := rfl
  have hBridge7 : q11EdgeS000G033082P08LogH0 = N3.frac (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852) (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877) := rfl
  have hBridge8 : q11EdgeS000G033082P08LogP6 = N3.frac (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625) (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (22966394123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22966394122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57326132491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57326132490 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11393344245 : Int) * 1 < (0 : Int) * 57326132491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11393344244 rfl
  have hBridge16 : q11EdgeS000G033082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082P08LogY) = N3.frac (11393344245) (57326132491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11393344245) (57326132491))
  have hInt18 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11393344245 : Int) * (29911327086157356392234707049926813994033694237991229223629129654222541116019707285434573338048932144918753852 : Int) * (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) = (-340790046317383535615881262256544593890109254582507031835510762360295228773479009307090568465090240581705590192255781740 : Int) * 57326132491 * 29513258104763797646593238066370185830169987732026421784187046694260968450867378558892659323942732036718423877 := rfl
  have hBridge22 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0) = N3.frac (-340790046317383535615881262256544593890109254582507031835510762360295228773479009307090568465090240581705590192255781740) (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-340790046317383535615881262256544593890109254582507031835510762360295228773479009307090568465090240581705590192255781740 : Int) * (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) = (-681580092634767071231762524513089187780218509165014063671021524720590457546958018614181136930180481163411180384511563480 : Int) * 1 * 1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) = N3.frac (-681580092634767071231762524513089187780218509165014063671021524720590457546958018614181136930180481163411180384511563480) (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72207841016507116122974049397551310006966650540815301353192402925502401173775351642760321924070193584545090782297039167367474868418963194171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11393344245 : Int) * (4784258478539171922158427281263791078982625475968739546645633642475828493275705487222157008142708819541924684765869140625 : Int) * (72207841016507116122974049397551310006966650540815301353192402925502401173775351642760321924070193584545090782297039167367474868418963194171 : Int) = (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 57326132491 * 1259597287988047889239108889836642826297351142212348995165573813687720264348285383143453648689125791326446501588696179384955726481 := rfl
  have hBridge32 : ((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) = N3.frac (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125) (72207841016507116122974049397551310006966650540815301353192402925502401173775351642760321924070193584545090782297039167367474868418963194171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57326132491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11393344245 : Int) * (-11393344245 : Int) * (3286285466375685865081 : Int) = (129808293085074620025 : Int) * 57326132491 * 57326132491 := rfl
  have hBridge37 : (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) = N3.frac (129808293085074620025) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082P08LogY ^ 2) = (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogY) := pow_two q11EdgeS000G033082P08LogY
  have hBridge39 : (q11EdgeS000G033082P08LogY ^ 2) = N3.frac (129808293085074620025) (3286285466375685865081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3286285466375685865081 - (129808293085074620025 : Int) * 1) * (3286285466375685865081 : Int) = (3156477173290611245056 : Int) * 1 * 3286285466375685865081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2)) = N3.frac (3156477173290611245056) (3286285466375685865081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (72207841016507116122974049397551310006966650540815301353192402925502401173775351642760321924070193584545090782297039167367474868418963194171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3286285466375685865081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69355630919236250127611057507114482503929740062188356007139863521048810808557273450452680566563357795817341456592482699528435016184570576896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3156477173290611245056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 3286285466375685865081 * (69355630919236250127611057507114482503929740062188356007139863521048810808557273450452680566563357795817341456592482699528435016184570576896 : Int) = (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 72207841016507116122974049397551310006966650540815301353192402925502401173775351642760321924070193584545090782297039167367474868418963194171 * (3156477173290611245056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))) = N3.frac (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125) (69355630919236250127611057507114482503929740062188356007139863521048810808557273450452680566563357795817341456592482699528435016184570576896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69355630919236250127611057507114482503929740062188356007139863521048810808557273450452680566563357795817341456592482699528435016184570576896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * (34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 : Int) = (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 1 * 69355630919236250127611057507114482503929740062188356007139863521048810808557273450452680566563357795817341456592482699528435016184570576896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2)))) = N3.frac (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125) (34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G033082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G033082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G033082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734924611937 : Int) * 34359738368 - (22966394123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734924611936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22966394123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (734924611936 : Int) = (1 : Int) * 1099511627776 * (22966394123 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) / q11EdgeS000G033082P08LogDown) = N3.frac (1) (734924611936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-681580092634767071231762524513089187780218509165014063671021524720590457546958018614181136930180481163411180384511563480 : Int) * 34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 - (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607) * (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) = (-1075696006282641455755916680444792572991031819159415436483513941738970614653300763257256101050192229792931146958774393743237360784422327968065 : Int) * 1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 * 34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) = N3.frac (-1075696006282641455755916680444792572991031819159415436483513941738970614653300763257256101050192229792931146958774393743237360784422327968065) (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1075696006282641455755916680444792572991031819159415436483513941738970614653300763257256101050192229792931146958774393743237360784422327968065 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) * (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Int) = (369615509405571161227996833694907484250047033867938649085427597901103161833887749414447834053782958445788193453101112614071787720665989862662205513973350091 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogK : Rat) * L2.lo)) = N3.frac (369615509405571161227996833694907484250047033867938649085427597901103161833887749414447834053782958445788193453101112614071787720665989862662205513973350091) (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-681580092634767071231762524513089187780218509165014063671021524720590457546958018614181136930180481163411180384511563480 : Int) * 34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 + (54508703803056730426389305443237810416609036421618824513678939114880368115469780311157483585209149667838731143400654345762939453125 : Int) * 1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607) * (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) = (-1075695997888301070085180194780839534732409015001623827554214966632413990961724073474909933131939757670722098111609797659536591536929652186815 : Int) * 1691880944354769022148917960177441924352615541777991259112955247521207846744394367136933234651667545233430644033599887607 * 34677815459618125063805528753557241251964870031094178003569931760524405404278636725226340283281678897908670728296241349764217508092285288448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) = N3.frac (-1075695997888301070085180194780839534732409015001623827554214966632413990961724073474909933131939757670722098111609797659536591536929652186815) (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734924611936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1075695997888301070085180194780839534732409015001623827554214966632413990961724073474909933131939757670722098111609797659536591536929652186815 : Int) * 734924611936 + (1 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) * (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) = (-1075695997884667783422815530394957783592034443290606932692216069557181988582716487090817056192849884972439895082288705008532327015718981836479 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 * 734924611936 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) / q11EdgeS000G033082P08LogDown)) = N3.frac (-1075695997884667783422815530394957783592034443290606932692216069557181988582716487090817056192849884972439895082288705008532327015718981836479) (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1075695997884667783422815530394957783592034443290606932692216069557181988582716487090817056192849884972439895082288705008532327015718981836479 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496) * (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Int) = (369615513410037061809247664269050600737984198929332583033800995334471309577522526918414844586863917693536415841510907426199855411888255447377974684793159989 : Int) * 2670191790390595629913025714023907576401294992394251706274884745560379216129455027842428201812689275138967646078810583931844748123105967210496 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) / q11EdgeS000G033082P08LogDown)) + ((q11EdgeS000G033082P08LogK : Rat) * L2.hi)) = N3.frac (369615513410037061809247664269050600737984198929332583033800995334471309577522526918414844586863917693536415841510907426199855411888255447377974684793159989) (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319181319307 : Int) * 1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 ≤ (369615509405571161227996833694907484250047033867938649085427597901103161833887749414447834053782958445788193453101112614071787720665989862662205513973350091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97221705326922055822070083762106234385051629925519430731372297476471042803178443846128730700523027268418897863191639755103117851404333503080872039327727616 rfl
  have hInt115 : (369615509405571161227996833694907484250047033867938649085427597901103161833887749414447834053782958445788193453101112614071787720665989862662205513973350091 : Int) * 1099511627776 < ((319181319307 : Int)+1) * 1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176024959860243981695966622220057946561915968223900213755476889211179263960210679995361157401383403519128998559581046217036597401999314496919127960672272383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogK : Rat) * L2.lo))) = N3.frac (319181319307) 1099511627776 := root129_rdn_cert (319181319307 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319181322766 : Int)-1) * 1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 < (369615513410037061809247664269050600737984198929332583033800995334471309577522526918414844586863917693536415841510907426199855411888255447377974684793159989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167074209683649589179227463475745144831136520380649754624877355455646011233942248606478673191253824818693077940335361849275151647009336807047853376184254463 rfl
  have hInt119 : (369615513410037061809247664269050600737984198929332583033800995334471309577522526918414844586863917693536415841510907426199855411888255447377974684793159989 : Int) * 1099511627776 ≤ (319181322766 : Int) * 1273246665187166037518036705982164180946967598149419644486849186687650306763389123841489888101906430787547896422772685972139715253403648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1106172455503516448338809242506419036115831077768769889861971831232004295529446875235011214910652605968854818482437324122864563606394311192952146623815745536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) / q11EdgeS000G033082P08LogDown)) + ((q11EdgeS000G033082P08LogK : Rat) * L2.hi))) = N3.frac (319181322766) 1099511627776 := root129_rup_cert (319181322766 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082P08LogPositive.lo = N3.frac (319181319307) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G033082P08LogPositive.hi = N3.frac (159590661383) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319181319307 : Int) * 1099511627776 = (319181319307 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogK : Rat) * L2.lo))) = q11EdgeS000G033082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319181322766 : Int) * 549755813888 = (159590661383 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082P08LogY * q11EdgeS000G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082P08LogY) * q11EdgeS000G033082P08LogP6) / ((1 : Rat) - (q11EdgeS000G033082P08LogY ^ 2))))) + ((q11EdgeS000G033082P08LogUp - q11EdgeS000G033082P08LogDown) / q11EdgeS000G033082P08LogDown)) + ((q11EdgeS000G033082P08LogK : Rat) * L2.hi))) = q11EdgeS000G033082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082P08LogValue : QI := ⟨((319181319307 : Rat) / 1099511627776), ((159590661383 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082P08LogValue_exact : logI q11EdgeS000G033082P08LogArgument = q11EdgeS000G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P08LogArgument q11EdgeS000G033082P08LogK q11EdgeS000G033082P08LogPositive q11EdgeS000G033082P08LogValue q11EdgeS000G033082P08LogK_exact q11EdgeS000G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08LogArgument = N3.frac (2091541491351303531768169716584022141152321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (2091541491351303531768169716584022141152321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091541491351303531768169716584022141152320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P08LogPositive.lo = N3.frac (319181319307) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G033082P08LogPositive.hi = N3.frac (159590661383) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G033082P08LogValue.lo = N3.frac (319181319307) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G033082P08LogValue.hi = N3.frac (159590661383) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319181319307 : Int) * 1099511627776 = (319181319307 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G033082P08LogPositive.lo = q11EdgeS000G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159590661383 : Int) * 549755813888 = (159590661383 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G033082P08LogPositive.hi = q11EdgeS000G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P08AtanMagnitude : Rat := ((1444343992311284870111 : Rat) / 73565774825000000000)
def q11EdgeS000G033082P08AtanReduced : Rat := ((73565774825000000000 : Rat) / 1444343992311284870111)
def q11EdgeS000G033082P08AtanRatio : Rat := ((73565774825000000000 : Rat) / 1444343992311284870111)
def q11EdgeS000G033082P08AtanDown : Rat := ((28001094357 : Rat) / 549755813888)
def q11EdgeS000G033082P08AtanUp : Rat := ((56002188715 : Rat) / 1099511627776)
def q11EdgeS000G033082P08AtanIndex : Nat := 0
theorem q11EdgeS000G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P08AtanArgument = q11EdgeS000G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P08AtanArgument = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (1444343992311284870111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444343992311284870111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P08AtanMagnitude = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444343992311284870111 : Int) * 73565774825000000000 = (1444343992311284870111 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082P08AtanArgument = q11EdgeS000G033082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P08AtanMagnitude = q11EdgeS000G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P08AtanMagnitude = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (1444343992311284870111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1370778217486284870110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (1444343992311284870111 : Int) = (73565774825000000000 : Int) * 1 * (1444343992311284870111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P08AtanMagnitude) = N3.frac (73565774825000000000) (1444343992311284870111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P08AtanReduced = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hInt14 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 1444343992311284870111 = (73565774825000000000 : Int) * 1444343992311284870111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P08AtanMagnitude) = q11EdgeS000G033082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P08AtanIndex_exact : atIdx q11EdgeS000G033082P08AtanReduced = q11EdgeS000G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P08AtanReduced = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1444343992311284870111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444343992311284870110 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 1444343992311284870111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855817793711284870110 rfl
  have hBridge13 : q11EdgeS000G033082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P08AtanIndex]
theorem q11EdgeS000G033082P08AtanRatio_exact : (q11EdgeS000G033082P08AtanReduced - (q11EdgeS000G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P08AtanReduced * ((q11EdgeS000G033082P08AtanIndex : Rat) / 4)) = q11EdgeS000G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P08AtanReduced = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 1444343992311284870111) * (1444343992311284870111 : Int) = (73565774825000000000 : Int) * 1444343992311284870111 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P08AtanReduced - ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (1444343992311284870111) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1444343992311284870111 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P08AtanReduced * ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P08AtanReduced * ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (1444343992311284870111 : Int) = (73565774825000000000 : Int) * 1444343992311284870111 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P08AtanReduced - ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P08AtanReduced * ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (1444343992311284870111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P08AtanRatio = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hInt35 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1444343992311284870111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 1444343992311284870111 = (73565774825000000000 : Int) * 1444343992311284870111 := rfl
  have hBridge38 : ((q11EdgeS000G033082P08AtanReduced - ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P08AtanReduced * ((q11EdgeS000G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P08AtanDown_exact : rdn q11EdgeS000G033082P08AtanRatio = q11EdgeS000G033082P08AtanDown := by
  have hBridge1 : q11EdgeS000G033082P08AtanRatio = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hInt2 : 0 < (1444343992311284870111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56002188714 : Int) * 1444343992311284870111 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1089691211430799872746 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((56002188714 : Int)+1) * 1444343992311284870111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354652780880484997364 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P08AtanRatio) = N3.frac (56002188714) 1099511627776 := root129_rdn_cert (56002188714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56002188714 : Int) * 549755813888 = (28001094357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P08AtanRatio) = q11EdgeS000G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P08AtanUp_exact : rup q11EdgeS000G033082P08AtanRatio = q11EdgeS000G033082P08AtanUp := by
  have hBridge1 : q11EdgeS000G033082P08AtanRatio = N3.frac (73565774825000000000) (1444343992311284870111) := rfl
  have hInt2 : 0 < (1444343992311284870111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56002188715 : Int)-1) * 1444343992311284870111 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089691211430799872745 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (56002188715 : Int) * 1444343992311284870111 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354652780880484997365 rfl
  have hBridge5 : (rup q11EdgeS000G033082P08AtanRatio) = N3.frac (56002188715) 1099511627776 := root129_rup_cert (56002188715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P08AtanUp = N3.frac (56002188715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56002188715 : Int) * 1099511627776 = (56002188715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P08AtanRatio) = q11EdgeS000G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P08AtanH0 : Rat := ((970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G033082P08AtanH1 : Rat := ((3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G033082P08AtanH2 : Rat := ((2121806751138177139419067207635363335194789963893755500736704100916317093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G033082P08AtanH3 : Rat := ((1002759286186616101671091362451380526244010872535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G033082P08AtanH4 : Rat := ((3317489452373523675250943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P08AtanP1 : Rat := ((784061285189617243449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082P08AtanP2 : Rat := ((614752098933194304149516242943197333415601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082P08AtanP3 : Rat := ((482003320762575053670349775127554455580149636155998637511647849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082P08AtanP4 : Rat := ((377920143142767917505982041365916339652991442448500642276472581145184398756990191201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082P08AtanP5 : Rat := ((296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082P08AtanP6 : Rat := ((232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082P08AtanH6_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 6 0 = q11EdgeS000G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P08AtanH5_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 5 1 = q11EdgeS000G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-784061285189617243449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH6)) = q11EdgeS000G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 5 0 q11EdgeS000G033082P08AtanH6 q11EdgeS000G033082P08AtanH5 q11EdgeS000G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f6b828f52d5fa50 : q11EdgeS000G033082P08AtanH4 = N3.frac (3317489452373523675250943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanH4_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 4 2 = q11EdgeS000G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH4 = N3.frac (3317489452373523675250943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f6b828f52d5fa50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-784061285189617243449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-784061285189617243449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH5) = N3.frac (-784061285189617243449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-784061285189617243449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317489452373523675250943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH5)) = N3.frac (3317489452373523675250943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317489452373523675250943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317489452373523675250943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH5)) = q11EdgeS000G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 4 1 q11EdgeS000G033082P08AtanH5 q11EdgeS000G033082P08AtanH4 q11EdgeS000G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e1f6b0acf320de8 : q11EdgeS000G033082P08AtanH3 = N3.frac (1002759286186616101671091362451380526244010872535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanH3_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 3 3 = q11EdgeS000G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH3 = N3.frac (1002759286186616101671091362451380526244010872535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e1f6b0acf320de8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH4 = N3.frac (3317489452373523675250943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f6b828f52d5fa50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-784061285189617243449 : Int) * (3317489452373523675250943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-289012782625664941991708577294864252777535823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH4) = N3.frac (-289012782625664941991708577294864252777535823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-289012782625664941991708577294864252777535823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002759286186616101671091362451380526244010872535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH4)) = N3.frac (1002759286186616101671091362451380526244010872535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002759286186616101671091362451380526244010872535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002759286186616101671091362451380526244010872535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH4)) = q11EdgeS000G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 3 2 q11EdgeS000G033082P08AtanH4 q11EdgeS000G033082P08AtanH3 q11EdgeS000G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c1ea8d3529667ca : q11EdgeS000G033082P08AtanH2 = N3.frac (2121806751138177139419067207635363335194789963893755500736704100916317093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanH2_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 2 4 = q11EdgeS000G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH2 = N3.frac (2121806751138177139419067207635363335194789963893755500736704100916317093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c1ea8d3529667ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH3 = N3.frac (1002759286186616101671091362451380526244010872535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e1f6b0acf320de8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-784061285189617243449 : Int) * (1002759286186616101671091362451380526244010872535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-786224734663301422167519589192100832030319906944711650670672002773215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH3) = N3.frac (-786224734663301422167519589192100832030319906944711650670672002773215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-786224734663301422167519589192100832030319906944711650670672002773215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121806751138177139419067207635363335194789963893755500736704100916317093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH3)) = N3.frac (2121806751138177139419067207635363335194789963893755500736704100916317093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121806751138177139419067207635363335194789963893755500736704100916317093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121806751138177139419067207635363335194789963893755500736704100916317093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH3)) = q11EdgeS000G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 2 3 q11EdgeS000G033082P08AtanH3 q11EdgeS000G033082P08AtanH2 q11EdgeS000G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_228c5573fd3c89ad : q11EdgeS000G033082P08AtanH1 = N3.frac (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanH1_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 1 5 = q11EdgeS000G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH1 = N3.frac (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228c5573fd3c89ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH2 = N3.frac (2121806751138177139419067207635363335194789963893755500736704100916317093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c1ea8d3529667ca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-784061285189617243449 : Int) * (2121806751138177139419067207635363335194789963893755500736704100916317093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1663626528221405527772837480803256469177400065546840619803502820783291777758370467199860973757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH2) = N3.frac (-1663626528221405527772837480803256469177400065546840619803502820783291777758370467199860973757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1663626528221405527772837480803256469177400065546840619803502820783291777758370467199860973757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH2)) = N3.frac (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH2)) = q11EdgeS000G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 1 4 q11EdgeS000G033082P08AtanH2 q11EdgeS000G033082P08AtanH1 q11EdgeS000G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a37b25253379d19 : q11EdgeS000G033082P08AtanH0 = N3.frac (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanH0_exact : hsum (-q11EdgeS000G033082P08AtanDown ^ 2) 0 6 = q11EdgeS000G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge8 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (-784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P08AtanH0 = N3.frac (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a37b25253379d19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P08AtanH1 = N3.frac (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228c5573fd3c89ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-784061285189617243449 : Int) * (3207333373655766962018569600351643215444191397878794307943757534551535259141516340781370743135689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-838248642326697168345137973957844026577110906932288045433867734250958527011397263090294551885775356595150328917783787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH1) = N3.frac (-838248642326697168345137973957844026577110906932288045433867734250958527011397263090294551885775356595150328917783787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-838248642326697168345137973957844026577110906932288045433867734250958527011397263090294551885775356595150328917783787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH1)) = N3.frac (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P08AtanDown ^ 2)) * q11EdgeS000G033082P08AtanH1)) = q11EdgeS000G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P08AtanDown ^ 2) 0 5 q11EdgeS000G033082P08AtanH1 q11EdgeS000G033082P08AtanH0 q11EdgeS000G033082P08AtanH1_exact hBridge33
theorem q11EdgeS000G033082P08AtanP0_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98935ba353cbd1c8 : q11EdgeS000G033082P08AtanP1 = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP1_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP1 = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98935ba353cbd1c8
  have hBridge2 : q11EdgeS000G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP0 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (784061285189617243449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (784061285189617243449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP0 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 0 q11EdgeS000G033082P08AtanP0 q11EdgeS000G033082P08AtanP1 q11EdgeS000G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f07e0ed81ec603dc : q11EdgeS000G033082P08AtanP2 = N3.frac (614752098933194304149516242943197333415601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP2_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP2 = N3.frac (614752098933194304149516242943197333415601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f07e0ed81ec603dc
  have hBridge2 : q11EdgeS000G033082P08AtanP1 = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98935ba353cbd1c8
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (784061285189617243449 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (614752098933194304149516242943197333415601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP1 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (614752098933194304149516242943197333415601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (614752098933194304149516242943197333415601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (614752098933194304149516242943197333415601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP1 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 1 q11EdgeS000G033082P08AtanP1 q11EdgeS000G033082P08AtanP2 q11EdgeS000G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46a22861130738d6 : q11EdgeS000G033082P08AtanP3 = N3.frac (482003320762575053670349775127554455580149636155998637511647849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP3_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP3 = N3.frac (482003320762575053670349775127554455580149636155998637511647849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46a22861130738d6
  have hBridge2 : q11EdgeS000G033082P08AtanP2 = N3.frac (614752098933194304149516242943197333415601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f07e0ed81ec603dc
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (614752098933194304149516242943197333415601 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (482003320762575053670349775127554455580149636155998637511647849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP2 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (482003320762575053670349775127554455580149636155998637511647849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (482003320762575053670349775127554455580149636155998637511647849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (482003320762575053670349775127554455580149636155998637511647849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP2 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 2 q11EdgeS000G033082P08AtanP2 q11EdgeS000G033082P08AtanP3 q11EdgeS000G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_de79caaea25f1ef9 : q11EdgeS000G033082P08AtanP4 = N3.frac (377920143142767917505982041365916339652991442448500642276472581145184398756990191201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP4_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP4 = N3.frac (377920143142767917505982041365916339652991442448500642276472581145184398756990191201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de79caaea25f1ef9
  have hBridge2 : q11EdgeS000G033082P08AtanP3 = N3.frac (482003320762575053670349775127554455580149636155998637511647849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46a22861130738d6
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (482003320762575053670349775127554455580149636155998637511647849 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (377920143142767917505982041365916339652991442448500642276472581145184398756990191201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP3 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (377920143142767917505982041365916339652991442448500642276472581145184398756990191201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377920143142767917505982041365916339652991442448500642276472581145184398756990191201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (377920143142767917505982041365916339652991442448500642276472581145184398756990191201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP3 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 3 q11EdgeS000G033082P08AtanP3 q11EdgeS000G033082P08AtanP4 q11EdgeS000G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ef8c3a1276cec72 : q11EdgeS000G033082P08AtanP5 = N3.frac (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP5_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP5 = N3.frac (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ef8c3a1276cec72
  have hBridge2 : q11EdgeS000G033082P08AtanP4 = N3.frac (377920143142767917505982041365916339652991442448500642276472581145184398756990191201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de79caaea25f1ef9
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377920143142767917505982041365916339652991442448500642276472581145184398756990191201 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP4 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP4 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 4 q11EdgeS000G033082P08AtanP4 q11EdgeS000G033082P08AtanP5 q11EdgeS000G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ceddb2ae0fd2392 : q11EdgeS000G033082P08AtanP6 = N3.frac (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanP6_exact : (q11EdgeS000G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P08AtanP6 = N3.frac (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ceddb2ae0fd2392
  have hBridge2 : q11EdgeS000G033082P08AtanP5 = N3.frac (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ef8c3a1276cec72
  have hBridge3 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28001094357 : Int) * (28001094357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (784061285189617243449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P08AtanDown ^ 2) = (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanDown) := pow_two q11EdgeS000G033082P08AtanDown
  have hBridge10 : (q11EdgeS000G033082P08AtanDown ^ 2) = N3.frac (784061285189617243449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296312553131562727643097426717722066122323871527123210430487436171530814235337969398552655360465074692249 : Int) * (784061285189617243449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P08AtanP5 * (q11EdgeS000G033082P08AtanDown ^ 2)) = N3.frac (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P08AtanP5 * (q11EdgeS000G033082P08AtanDown ^ 2)) = q11EdgeS000G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P08AtanDown ^ 2) 5 q11EdgeS000G033082P08AtanP5 q11EdgeS000G033082P08AtanP6 q11EdgeS000G033082P08AtanP5_exact hBridge19
def q11EdgeS000G033082P08AtanSeries : QI := ⟨((106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Rat) / (5005 * 2 ^ 507)), ((106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G033082P08AtanShifted : QI := ⟨((106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Rat) / (5005 * 2 ^ 507)), ((106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G033082P08AtanPositive : QI := ⟨((60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G033082P08AtanValue : QI := ⟨((1671154989951 : Rat) / 1099511627776), ((1671154989953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_632455ec66495711 : q11EdgeS000G033082P08AtanSeries.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5134ddb242a9914 : q11EdgeS000G033082P08AtanSeries.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanSeries_exact : atser q11EdgeS000G033082P08AtanRatio = q11EdgeS000G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P08AtanRatio q11EdgeS000G033082P08AtanDown q11EdgeS000G033082P08AtanUp q11EdgeS000G033082P08AtanH0 q11EdgeS000G033082P08AtanP6 q11EdgeS000G033082P08AtanSeries
    q11EdgeS000G033082P08AtanDown_exact q11EdgeS000G033082P08AtanUp_exact q11EdgeS000G033082P08AtanH0_exact q11EdgeS000G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08AtanDown = N3.frac (28001094357) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P08AtanUp = N3.frac (56002188715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P08AtanH0 = N3.frac (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a37b25253379d19
  have hBridge7 : q11EdgeS000G033082P08AtanP6 = N3.frac (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ceddb2ae0fd2392
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28001094357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28001094357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28001094357 : Int) * (970027184036833270622210410093580800130587664717336317852812081746363625922679872202157225968478546032880163352242162453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (27161822709070372574169429792938021184460143121610413969899534738769525231093610287837305863292738475196845478499706218360175577721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) = N3.frac (27161822709070372574169429792938021184460143121610413969899534738769525231093610287837305863292738475196845478499706218360175577721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28001094357 : Int) * (232327201226149815818094266825806182183083963910367097684436103579822122902728387621787146624327055620556431397747147386326801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) = N3.frac (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat)) = N3.frac (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27161822709070372574169429792938021184460143121610413969899534738769525231093610287837305863292738475196845478499706218360175577721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) - ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat))) = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27161822709070372574169429792938021184460143121610413969899534738769525231093610287837305863292738475196845478499706218360175577721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6505415883231147088540628713310133789902466322707771792770131546676024744675348314540132721597575916059187824411515271192122686438961957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106719043537567982100761618883598163363315011865474667826613680514078557762800395456408516507820145151297112777785592339760013135383650551019610017987144357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) + ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat))) = N3.frac (106719043537567982100761618883598163363315011865474667826613680514078557762800395456408516507820145151297112777785592339760013135383650551019610017987144357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56002188715 : Int) * 549755813888 - (28001094357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082P08AtanUp - q11EdgeS000G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((106719043537567982100761618883598163363315011865474667826613680514078557762800395456408516507820145151297112777785592339760013135383650551019610017987144357 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) + ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P08AtanUp - q11EdgeS000G033082P08AtanDown)) = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P08AtanSeries.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_632455ec66495711
  have hBridge52 : q11EdgeS000G033082P08AtanSeries.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5134ddb242a9914
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) - ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat))) = q11EdgeS000G033082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanH0) + ((q11EdgeS000G033082P08AtanDown * q11EdgeS000G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P08AtanUp - q11EdgeS000G033082P08AtanDown)) = q11EdgeS000G033082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3211bc9316803ca0 : q11EdgeS000G033082P08AtanShifted.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c392e2a122a7c391 : q11EdgeS000G033082P08AtanShifted.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanShifted_exact : atanS q11EdgeS000G033082P08AtanReduced = q11EdgeS000G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P08AtanReduced q11EdgeS000G033082P08AtanRatio q11EdgeS000G033082P08AtanIndex q11EdgeS000G033082P08AtanSeries q11EdgeS000G033082P08AtanShifted
    q11EdgeS000G033082P08AtanIndex_exact q11EdgeS000G033082P08AtanRatio_exact q11EdgeS000G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08AtanSeries.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_632455ec66495711
  have hBridge5 : q11EdgeS000G033082P08AtanSeries.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5134ddb242a9914
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P08AtanSeries.lo) = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P08AtanSeries.hi) = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P08AtanShifted.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3211bc9316803ca0
  have hBridge17 : q11EdgeS000G033082P08AtanShifted.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c392e2a122a7c391
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P08AtanSeries.lo) = q11EdgeS000G033082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P08AtanSeries.hi) = q11EdgeS000G033082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d5666cd49c4fc3f : q11EdgeS000G033082P08AtanPositive.lo = N3.frac (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1aa01bf10fb3e7fa : q11EdgeS000G033082P08AtanPositive.hi = N3.frac (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P08AtanPositive_exact : atanP q11EdgeS000G033082P08AtanMagnitude = q11EdgeS000G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P08AtanMagnitude q11EdgeS000G033082P08AtanReduced q11EdgeS000G033082P08AtanShifted q11EdgeS000G033082P08AtanPositive
    q11EdgeS000G033082P08AtanReduced_exact q11EdgeS000G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08AtanMagnitude = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (1444343992311284870111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1370778217486284870110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P08AtanShifted.lo = N3.frac (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3211bc9316803ca0
  have hBridge24 : q11EdgeS000G033082P08AtanShifted.hi = N3.frac (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c392e2a122a7c391
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (106719043539475251570284512086486944385667892402617213444782403733078811740208230606895934345796479629548184227450501249704183075275217582059018937415608997 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P08AtanShifted.hi) = N3.frac (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (106719043537567977091591388795614905187030902616671649601714612029094277329799104515869463107801942955394917147652136974185388338516891733085141459986437467 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P08AtanShifted.lo) = N3.frac (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P08AtanPositive.lo = N3.frac (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d5666cd49c4fc3f
  have hBridge46 : q11EdgeS000G033082P08AtanPositive.hi = N3.frac (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aa01bf10fb3e7fa
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P08AtanShifted.hi) = q11EdgeS000G033082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P08AtanShifted.lo) = q11EdgeS000G033082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P08AtanValue_exact : atanI q11EdgeS000G033082P08AtanArgument = q11EdgeS000G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P08AtanArgument q11EdgeS000G033082P08AtanMagnitude q11EdgeS000G033082P08AtanPositive q11EdgeS000G033082P08AtanValue
    q11EdgeS000G033082P08AtanMagnitude_exact q11EdgeS000G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08AtanArgument = N3.frac (1444343992311284870111) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (1444343992311284870111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444343992311284870111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P08AtanPositive.lo = N3.frac (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d5666cd49c4fc3f
  have hBridge10 : q11EdgeS000G033082P08AtanPositive.hi = N3.frac (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aa01bf10fb3e7fa
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1671154989951 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11048694061706196141664403495552815998069413320074283183083331043939254328943929450136896645669879183468905133661437085114872517591909369368406382720691749133473697234944 rfl
  have hInt13 : (60793741057870989494817181131340297117018515205826888769135622966646068682553066762027639185468223345517079415279383022727448671364212298674184285684981128969533066764719 : Int) * 1099511627776 < ((1671154989951 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28949645763782549120581725490341065244226224962263459178644875248348708686205963487340561391662030744607725369410921692719923305191675572604028384332108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P08AtanPositive.lo) = N3.frac (1671154989951) 1099511627776 := root129_rdn_cert (1671154989951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1671154989953 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11048799331513058485710752394958785187702073619484147431491226703957940838908817860280343022666523294392979306949747951593957247726066942458314475097863023354471207927807 rfl
  have hInt17 : (60793741057907367868710507854173643690593787556573496157583349016181241708525089867674001623949325148502372953173378316758677975932612229026025300424913220129895728881233 : Int) * 1099511627776 ≤ (1671154989953 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28949540493975686776535376590935096054593564662853594930236979588330022176241075077197115014665386633683651196122610826240838575057517999514120291954936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G033082P08AtanPositive.hi) = N3.frac (1671154989953) 1099511627776 := root129_rup_cert (1671154989953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P08AtanValue.lo = N3.frac (1671154989951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082P08AtanValue.hi = N3.frac (1671154989953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671154989951 : Int) * 1099511627776 = (1671154989951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P08AtanPositive.lo) = q11EdgeS000G033082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671154989953 : Int) * 1099511627776 = (1671154989953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P08AtanPositive.hi) = q11EdgeS000G033082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P08 : EV := ⟨⟨((-987051584215 : Rat) / 1099511627776), ((-987051582217 : Rat) / 1099511627776)⟩, ⟨((319181319307 : Rat) / 2199023255552), ((159590661383 : Rat) / 1099511627776)⟩, ⟨((1671154989951 : Rat) / 1099511627776), ((1671154989953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082P08AtU_exact : edge q11EdgeS000G033082P08U q11EdgeS000G033082Y = q11EdgeS000G033082P08 := by
  refine q11Edge082_exact q11EdgeS000G033082P08U q11EdgeS000G033082Y q11EdgeS000G033082P08LogArgument q11EdgeS000G033082P08AtanArgument q11EdgeS000G033082P08LogValue q11EdgeS000G033082P08AtanValue q11EdgeS000G033082P08
    q11EdgeS000G033082P08LogArgument_exact q11EdgeS000G033082P08AtanArgument_exact q11EdgeS000G033082P08LogValue_exact q11EdgeS000G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P08U = N3.frac (1444343992311284870111) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (1444343992311284870111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444343992311284870111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P08LogValue.lo = N3.frac (319181319307) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G033082P08LogValue.hi = N3.frac (159590661383) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319181319307 : Int) * (2199023255552 : Int) = (319181319307 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) = N3.frac (319181319307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159590661383 : Int) * (1099511627776 : Int) = (159590661383 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) = N3.frac (159590661383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P08AtanValue.lo = N3.frac (1671154989951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082P08AtanValue.hi = N3.frac (1671154989953) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319181319307 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879841936245 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879841936245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1444343992311284870111 : Int) * (-1879841936245 : Int) * (550118917414793527773236297728000 : Int) = (-543027681422055828598647113614639 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (-543027681422055828598647113614639) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1671154989951 : Int) * (4297804042303074435728408576 : Int) = (384186911526282511823671875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.lo) = N3.frac (384186911526282511823671875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-543027681422055828598647113614639 : Int) * 4297804042303074435728408576 + (384186911526282511823671875 : Int) * 550118917414793527773236297728000) * (550118917414793527773236297728000 : Int) = (-493851756746691667085217113614639 : Int) * 550118917414793527773236297728000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.lo)) = N3.frac (-493851756746691667085217113614639) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159590661383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939920966393 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939920966393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1444343992311284870111 : Int) * (-939920966393 : Int) * (1375297293536983819433090744320000 : Int) = (-1357569201057146636794250601179623 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1357569201057146636794250601179623) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1671154989953 : Int) * (4297804042303074435728408576 : Int) = (384186911526742297916328125 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.hi) = N3.frac (384186911526742297916328125) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1357569201057146636794250601179623 : Int) * 4297804042303074435728408576 + (384186911526742297916328125 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (-1234629389368589101461025601179623 : Int) * 1375297293536983819433090744320000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.hi)) = N3.frac (-1234629389368589101461025601179623) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550118917414793527773236297728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-987051584215 : Int) * 550118917414793527773236297728000 ≤ (-493851756746691667085217113614639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320558886059339053159747090907136 rfl
  have hInt80 : (-493851756746691667085217113614639 : Int) * 1099511627776 < ((-987051584215 : Int)+1) * 550118917414793527773236297728000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229560031355454474613489206820863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.lo))) = N3.frac (-987051584215) 1099511627776 := root129_rdn_cert (-987051584215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-987051582217 : Int)-1) * 1375297293536983819433090744320000 < (-1234629389368589101461025601179623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066752678991556391611026009751551 rfl
  have hInt84 : (-1234629389368589101461025601179623 : Int) * 1099511627776 ≤ (-987051582217 : Int) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308544614545427427822064734568448 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.hi))) = N3.frac (-987051582217) 1099511627776 := root129_rup_cert (-987051582217 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P08.g.lo = N3.frac (-987051584215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-987051584215 : Int) * 1099511627776 = (-987051584215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.lo))) = q11EdgeS000G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P08.g.hi = N3.frac (-987051582217) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-987051582217 : Int) * 1099511627776 = (-987051582217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P08AtanValue.hi))) = q11EdgeS000G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P08.l.lo = N3.frac (319181319307) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319181319307 : Int) * 2199023255552 = (319181319307 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.lo) = q11EdgeS000G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P08.l.hi = N3.frac (159590661383) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159590661383 : Int) * 1099511627776 = (159590661383 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P08LogValue.hi) = q11EdgeS000G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P08.a.lo = N3.frac (1671154989951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671154989951 : Int) * 1099511627776 = (1671154989951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082P08AtanValue.lo = q11EdgeS000G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P08.a.hi = N3.frac (1671154989953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671154989953 : Int) * 1099511627776 = (1671154989953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082P08AtanValue.hi = q11EdgeS000G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P08_exact : edge (q11EdgeS000G033082X - pinnedEdge 8) q11EdgeS000G033082Y = q11EdgeS000G033082P08 := by
  rw [q11EdgeS000G033082P08U_exact]
  exact q11EdgeS000G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
