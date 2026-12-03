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
def q11EdgeS000G033082F04U : Rat := ((8636591202859857928861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082F04LogArgument : Rat := ((74596119528541890255261689619669128536757321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082F04AtanArgument : Rat := ((8636591202859857928861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082F04U_exact : q11EdgeS000G033082X + frequencyEdge 4 = q11EdgeS000G033082F04U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 2 + (9 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (8636591202859857928861 : Int) * 1250825601834534445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G033082X + frequencyEdge 4) = N3.frac (8636591202859857928861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082F04U = N3.frac (8636591202859857928861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8636591202859857928861 : Int) * 1250825601834534445000 = (8636591202859857928861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X + frequencyEdge 4) = q11EdgeS000G033082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082F04LogArgument_exact : q11EdgeS000G033082F04U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082F04LogArgument := by
  have hBridge1 : q11EdgeS000G033082F04U = N3.frac (8636591202859857928861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8636591202859857928861 : Int) * (8636591202859857928861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (74590707605316287651481064619669128536757321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082F04U * q11EdgeS000G033082F04U) = N3.frac (74590707605316287651481064619669128536757321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04U ^ 2) = (q11EdgeS000G033082F04U * q11EdgeS000G033082F04U) := pow_two q11EdgeS000G033082F04U
  have hBridge8 : (q11EdgeS000G033082F04U ^ 2) = N3.frac (74590707605316287651481064619669128536757321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74590707605316287651481064619669128536757321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082F04U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082F04LogArgument = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 = (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082F04U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082F04AtanArgument_exact : q11EdgeS000G033082F04U / q11EdgeS000G033082Y = q11EdgeS000G033082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G033082F04U = N3.frac (8636591202859857928861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8636591202859857928861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (8636591202859857928861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082F04U / q11EdgeS000G033082Y) = N3.frac (8636591202859857928861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082F04AtanArgument = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8636591202859857928861 : Int) * 73565774825000000000 = (8636591202859857928861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082F04U / q11EdgeS000G033082Y) = q11EdgeS000G033082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082F04LogK : Int := 6
def q11EdgeS000G033082F04LogDown : Rat := ((409555317985 : Rat) / 549755813888)
def q11EdgeS000G033082F04LogUp : Rat := ((819110635971 : Rat) / 1099511627776)
def q11EdgeS000G033082F04LogY : Rat := ((-140200495903 : Rat) / 959311131873)
theorem q11EdgeS000G033082F04LogK_exact : logRed q11EdgeS000G033082F04LogArgument = q11EdgeS000G033082F04LogK := by
  have hBridge1 : q11EdgeS000G033082F04LogArgument = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-269632369695868430829339152763706220782919 : Int) * 74596119528541890255261689619669128536757321 + (12855670753625278096589391117204535513083845 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082F04LogArgument.num = (74596119528541890255261689619669128536757321 : Int) ∧ q11EdgeS000G033082F04LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (-269632369695868430829339152763706220782919) (12855670753625278096589391117204535513083845) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74596119528541890255261689619669128536757321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74596119528541890255261689619669128536757321 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74596119528541890255261689619669128536757321 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50066069958551209572515220156526656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74596119528541890255261689619669128536757321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082F04LogArgument / pow2z (5 : Int)) = N3.frac (74596119528541890255261689619669128536757321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50066069958551209572515220156526656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50066069958551209572515220156526656799999999 rfl
  have hInt41 : (4 : Int) * 50066069958551209572515220156526656800000000 < (74596119528541890255261689619669128536757321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23524078751420832475724188232900758410271962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G033082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74596119528541890255261689619669128536757321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G033082F04LogDown_exact : rdn (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK) = q11EdgeS000G033082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogArgument = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100132139917102419145030440313053313600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74596119528541890255261689619669128536757321 : Int) * 1 * (100132139917102419145030440313053313600000000 : Int) = (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK) = N3.frac (74596119528541890255261689619669128536757321) (100132139917102419145030440313053313600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100132139917102419145030440313053313600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819110635970 : Int) * 100132139917102419145030440313053313600000000 ≤ (74596119528541890255261689619669128536757321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65369820855344872740260268573564869394948096 rfl
  have hInt18 : (74596119528541890255261689619669128536757321 : Int) * 1099511627776 < ((819110635970 : Int)+1) * 100132139917102419145030440313053313600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34762319061757546404770171739488444205051903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK)) = N3.frac (819110635970) 1099511627776 := root129_rdn_cert (819110635970 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F04LogDown = N3.frac (409555317985) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819110635970 : Int) * 549755813888 = (409555317985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK)) = q11EdgeS000G033082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F04LogUp_exact : rup (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK) = q11EdgeS000G033082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G033082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogArgument = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100132139917102419145030440313053313600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74596119528541890255261689619669128536757321 : Int) * 1 * (100132139917102419145030440313053313600000000 : Int) = (74596119528541890255261689619669128536757321 : Int) * 1564564686204725299141100629891458025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK) = N3.frac (74596119528541890255261689619669128536757321) (100132139917102419145030440313053313600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100132139917102419145030440313053313600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819110635971 : Int)-1) * 100132139917102419145030440313053313600000000 < (74596119528541890255261689619669128536757321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65369820855344872740260268573564869394948095 rfl
  have hInt18 : (74596119528541890255261689619669128536757321 : Int) * 1099511627776 ≤ (819110635971 : Int) * 100132139917102419145030440313053313600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34762319061757546404770171739488444205051904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK)) = N3.frac (819110635971) 1099511627776 := root129_rup_cert (819110635971 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F04LogUp = N3.frac (819110635971) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819110635971 : Int) * 1099511627776 = (819110635971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082F04LogArgument / pow2z q11EdgeS000G033082F04LogK)) = q11EdgeS000G033082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F04LogY_exact : logCoordinate q11EdgeS000G033082F04LogDown = q11EdgeS000G033082F04LogY := by
  have hBridge1 : q11EdgeS000G033082F04LogDown = N3.frac (409555317985) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409555317985 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140200495903 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082F04LogDown - (1 : Rat)) = N3.frac (-140200495903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409555317985 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959311131873 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082F04LogDown + (1 : Rat)) = N3.frac (959311131873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140200495903 : Int) * 549755813888 * (959311131873 : Int) = (-140200495903 : Int) * 549755813888 * (959311131873 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082F04LogDown - (1 : Rat)) / (q11EdgeS000G033082F04LogDown + (1 : Rat))) = N3.frac (-140200495903) (959311131873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082F04LogDown = ((q11EdgeS000G033082F04LogDown - (1 : Rat)) / (q11EdgeS000G033082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082F04LogDown = N3.frac (-140200495903) (959311131873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt23 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140200495903 : Int) * 959311131873 = (-140200495903 : Int) * 959311131873 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082F04LogDown = q11EdgeS000G033082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082F04LogH0 : Rat := ((28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412 : Rat) / 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985)
def q11EdgeS000G033082F04LogH1 : Rat := ((10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803 : Rat) / 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465)
def q11EdgeS000G033082F04LogH2 : Rat := ((6771597778016009083197715858809397069608163426715550885221279786234859872 : Rat) / 33340731529300300302618061003325045913881929511982175706622592891802190585)
def q11EdgeS000G033082F04LogH3 : Rat := ((1052610193315600241123695614775681762589371912639 : Rat) / 7245796823501166424389994778096767833255746654373)
def q11EdgeS000G033082F04LogH4 : Rat := ((127160023908062277030100 : Rat) / 1124784036121113373485491)
def q11EdgeS000G033082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F04LogP1 : Rat := ((19656179051447119785409 : Rat) / 920277847735456396488129)
def q11EdgeS000G033082F04LogP2 : Rat := ((386365374902548593719687918636222190209297281 : Rat) / 846911317032603867785843545491830006484437920641)
def q11EdgeS000G033082F04LogP3 : Rat := ((7594466988363988437898335194066244692252404037844285312077407172929 : Rat) / 779393724061565461619642984493312761623213936643739172362606067600570689)
def q11EdgeS000G033082F04LogP4 : Rat := ((149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961 : Rat) / 717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881)
def q11EdgeS000G033082F04LogP5 : Rat := ((2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049 : Rat) / 660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649)
def q11EdgeS000G033082F04LogP6 : Rat := ((57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041 : Rat) / 607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721)
theorem q11EdgeS000G033082F04LogH6_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 6 0 = q11EdgeS000G033082F04LogH6 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082F04LogH5_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 5 1 = q11EdgeS000G033082F04LogH5 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920277847735456396488129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH6)) = q11EdgeS000G033082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 5 0 q11EdgeS000G033082F04LogH6 q11EdgeS000G033082F04LogH5 q11EdgeS000G033082F04LogH6_exact hBridge32
theorem q11EdgeS000G033082F04LogH4_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 4 2 = q11EdgeS000G033082F04LogH4 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH4 = N3.frac (127160023908062277030100) (1124784036121113373485491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10123056325090020361369419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (1 : Int) * (10123056325090020361369419 : Int) = (19656179051447119785409 : Int) * 920277847735456396488129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH5) = N3.frac (19656179051447119785409) (10123056325090020361369419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10123056325090020361369419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1124784036121113373485491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10123056325090020361369419 + (19656179051447119785409 : Int) * 9) * (1124784036121113373485491 : Int) = (127160023908062277030100 : Int) * 9 * 10123056325090020361369419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH5)) = N3.frac (127160023908062277030100) (1124784036121113373485491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1124784036121113373485491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1124784036121113373485491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127160023908062277030100 : Int) * 1124784036121113373485491 = (127160023908062277030100 : Int) * 1124784036121113373485491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH5)) = q11EdgeS000G033082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 4 1 q11EdgeS000G033082F04LogH5 q11EdgeS000G033082F04LogH4 q11EdgeS000G033082F04LogH5_exact hBridge32
theorem q11EdgeS000G033082F04LogH3_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 3 3 = q11EdgeS000G033082F04LogH3 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH3 = N3.frac (1052610193315600241123695614775681762589371912639) (7245796823501166424389994778096767833255746654373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH4 = N3.frac (127160023908062277030100) (1124784036121113373485491) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1124784036121113373485491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1035113831928738060627142111156681119036535236339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (127160023908062277030100 : Int) * (1035113831928738060627142111156681119036535236339 : Int) = (2499480198123168642364786231285806221833810900 : Int) * 920277847735456396488129 * 1124784036121113373485491 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH4) = N3.frac (2499480198123168642364786231285806221833810900) (1035113831928738060627142111156681119036535236339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1035113831928738060627142111156681119036535236339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7245796823501166424389994778096767833255746654373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1035113831928738060627142111156681119036535236339 + (2499480198123168642364786231285806221833810900 : Int) * 7) * (7245796823501166424389994778096767833255746654373 : Int) = (1052610193315600241123695614775681762589371912639 : Int) * 7 * 1035113831928738060627142111156681119036535236339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH4)) = N3.frac (1052610193315600241123695614775681762589371912639) (7245796823501166424389994778096767833255746654373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7245796823501166424389994778096767833255746654373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7245796823501166424389994778096767833255746654373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1052610193315600241123695614775681762589371912639 : Int) * 7245796823501166424389994778096767833255746654373 = (1052610193315600241123695614775681762589371912639 : Int) * 7245796823501166424389994778096767833255746654373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH4)) = q11EdgeS000G033082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 3 2 q11EdgeS000G033082F04LogH4 q11EdgeS000G033082F04LogH3 q11EdgeS000G033082F04LogH4_exact hBridge32
theorem q11EdgeS000G033082F04LogH2_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 2 4 = q11EdgeS000G033082F04LogH2 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH2 = N3.frac (6771597778016009083197715858809397069608163426715550885221279786234859872) (33340731529300300302618061003325045913881929511982175706622592891802190585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH3 = N3.frac (1052610193315600241123695614775681762589371912639) (7245796823501166424389994778096767833255746654373) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7245796823501166424389994778096767833255746654373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6668146305860060060523612200665009182776385902396435141324518578360438117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (1052610193315600241123695614775681762589371912639 : Int) * (6668146305860060060523612200665009182776385902396435141324518578360438117 : Int) = (20690294431189804534820731628877577366355504863823148779352241574884351 : Int) * 920277847735456396488129 * 7245796823501166424389994778096767833255746654373 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH3) = N3.frac (20690294431189804534820731628877577366355504863823148779352241574884351) (6668146305860060060523612200665009182776385902396435141324518578360438117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6668146305860060060523612200665009182776385902396435141324518578360438117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33340731529300300302618061003325045913881929511982175706622592891802190585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6668146305860060060523612200665009182776385902396435141324518578360438117 + (20690294431189804534820731628877577366355504863823148779352241574884351 : Int) * 5) * (33340731529300300302618061003325045913881929511982175706622592891802190585 : Int) = (6771597778016009083197715858809397069608163426715550885221279786234859872 : Int) * 5 * 6668146305860060060523612200665009182776385902396435141324518578360438117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH3)) = N3.frac (6771597778016009083197715858809397069608163426715550885221279786234859872) (33340731529300300302618061003325045913881929511982175706622592891802190585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33340731529300300302618061003325045913881929511982175706622592891802190585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33340731529300300302618061003325045913881929511982175706622592891802190585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6771597778016009083197715858809397069608163426715550885221279786234859872 : Int) * 33340731529300300302618061003325045913881929511982175706622592891802190585 = (6771597778016009083197715858809397069608163426715550885221279786234859872 : Int) * 33340731529300300302618061003325045913881929511982175706622592891802190585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH3)) = q11EdgeS000G033082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 2 3 q11EdgeS000G033082F04LogH3 q11EdgeS000G033082F04LogH2 q11EdgeS000G033082F04LogH3_exact hBridge32
theorem q11EdgeS000G033082F04LogH1_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 1 5 = q11EdgeS000G033082F04LogH1 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH1 = N3.frac (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803) (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH2 = N3.frac (6771597778016009083197715858809397069608163426715550885221279786234859872) (33340731529300300302618061003325045913881929511982175706622592891802190585) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33340731529300300302618061003325045913881929511982175706622592891802190585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (6771597778016009083197715858809397069608163426715550885221279786234859872 : Int) * (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) = (133103738389064141429159237754025702023882584486786460513078684443082769389428621410043825207648 : Int) * 920277847735456396488129 * 33340731529300300302618061003325045913881929511982175706622592891802190585 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH2) = N3.frac (133103738389064141429159237754025702023882584486786460513078684443082769389428621410043825207648) (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 + (133103738389064141429159237754025702023882584486786460513078684443082769389428621410043825207648 : Int) * 3) * (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) = (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803 : Int) * 3 * 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH2)) = N3.frac (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803) (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803 : Int) * 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 = (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803 : Int) * 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH2)) = q11EdgeS000G033082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 1 4 q11EdgeS000G033082F04LogH2 q11EdgeS000G033082F04LogH1 q11EdgeS000G033082F04LogH2_exact hBridge32
theorem q11EdgeS000G033082F04LogH0_exact : hsum (q11EdgeS000G033082F04LogY ^ 2) 0 6 = q11EdgeS000G033082F04LogH0 := by
  have hBridge1 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt2 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge6 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge8 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F04LogH0 = N3.frac (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412) (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F04LogH1 = N3.frac (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803) (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465) := rfl
  have hInt19 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19656179051447119785409 : Int) * (10360682622959114823350540186554574999101763680267752776170433871180075051831264345820624874562803 : Int) * (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) = (203651432732101150611314688320884753436148943469897241134283121973214612283705897727933895529891341672360761020053541427 : Int) * 920277847735456396488129 * 30682736653710152045764142846401647891233643287342898946972065560210976847325507173231743148065465 := rfl
  have hBridge23 : ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH1) = N3.frac (203651432732101150611314688320884753436148943469897241134283121973214612283705897727933895529891341672360761020053541427) (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 + (203651432732101150611314688320884753436148943469897241134283121973214612283705897727933895529891341672360761020053541427 : Int) * 1) * (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) = (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412 : Int) * 1 * 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH1)) = N3.frac (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412) (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412 : Int) * 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 = (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412 : Int) * 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F04LogY ^ 2) * q11EdgeS000G033082F04LogH1)) = q11EdgeS000G033082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 0 5 q11EdgeS000G033082F04LogH1 q11EdgeS000G033082F04LogH0 q11EdgeS000G033082F04LogH1_exact hBridge32
theorem q11EdgeS000G033082F04LogP0_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F04LogP0 := by
  have hBridge1 : q11EdgeS000G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082F04LogP1_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F04LogP1 := by
  have hBridge1 : q11EdgeS000G033082F04LogP1 = N3.frac (19656179051447119785409) (920277847735456396488129) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19656179051447119785409 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 1 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP0 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19656179051447119785409 : Int) * 920277847735456396488129 = (19656179051447119785409 : Int) * 920277847735456396488129 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP0 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 0 q11EdgeS000G033082F04LogP0 q11EdgeS000G033082F04LogP1 q11EdgeS000G033082F04LogP0_exact hBridge19
theorem q11EdgeS000G033082F04LogP2_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F04LogP2 := by
  have hBridge1 : q11EdgeS000G033082F04LogP2 = N3.frac (386365374902548593719687918636222190209297281) (846911317032603867785843545491830006484437920641) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP1 = N3.frac (19656179051447119785409) (920277847735456396488129) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846911317032603867785843545491830006484437920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19656179051447119785409 : Int) * (19656179051447119785409 : Int) * (846911317032603867785843545491830006484437920641 : Int) = (386365374902548593719687918636222190209297281 : Int) * 920277847735456396488129 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP1 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (386365374902548593719687918636222190209297281) (846911317032603867785843545491830006484437920641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846911317032603867785843545491830006484437920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846911317032603867785843545491830006484437920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386365374902548593719687918636222190209297281 : Int) * 846911317032603867785843545491830006484437920641 = (386365374902548593719687918636222190209297281 : Int) * 846911317032603867785843545491830006484437920641 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP1 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 1 q11EdgeS000G033082F04LogP1 q11EdgeS000G033082F04LogP2 q11EdgeS000G033082F04LogP1_exact hBridge19
theorem q11EdgeS000G033082F04LogP3_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F04LogP3 := by
  have hBridge1 : q11EdgeS000G033082F04LogP3 = N3.frac (7594466988363988437898335194066244692252404037844285312077407172929) (779393724061565461619642984493312761623213936643739172362606067600570689) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP2 = N3.frac (386365374902548593719687918636222190209297281) (846911317032603867785843545491830006484437920641) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (846911317032603867785843545491830006484437920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779393724061565461619642984493312761623213936643739172362606067600570689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386365374902548593719687918636222190209297281 : Int) * (19656179051447119785409 : Int) * (779393724061565461619642984493312761623213936643739172362606067600570689 : Int) = (7594466988363988437898335194066244692252404037844285312077407172929 : Int) * 846911317032603867785843545491830006484437920641 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP2 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (7594466988363988437898335194066244692252404037844285312077407172929) (779393724061565461619642984493312761623213936643739172362606067600570689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779393724061565461619642984493312761623213936643739172362606067600570689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779393724061565461619642984493312761623213936643739172362606067600570689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7594466988363988437898335194066244692252404037844285312077407172929 : Int) * 779393724061565461619642984493312761623213936643739172362606067600570689 = (7594466988363988437898335194066244692252404037844285312077407172929 : Int) * 779393724061565461619642984493312761623213936643739172362606067600570689 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP2 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 2 q11EdgeS000G033082F04LogP2 q11EdgeS000G033082F04LogP3 q11EdgeS000G033082F04LogP2_exact hBridge19
theorem q11EdgeS000G033082F04LogP4_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F04LogP4 := by
  have hBridge1 : q11EdgeS000G033082F04LogP4 = N3.frac (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961) (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP3 = N3.frac (7594466988363988437898335194066244692252404037844285312077407172929) (779393724061565461619642984493312761623213936643739172362606067600570689) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (779393724061565461619642984493312761623213936643739172362606067600570689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7594466988363988437898335194066244692252404037844285312077407172929 : Int) * (19656179051447119785409 : Int) * (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 : Int) = (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961 : Int) * 779393724061565461619642984493312761623213936643739172362606067600570689 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP3 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961) (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961 : Int) * 717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 = (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961 : Int) * 717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP3 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 3 q11EdgeS000G033082F04LogP3 q11EdgeS000G033082F04LogP4 q11EdgeS000G033082F04LogP3_exact hBridge19
theorem q11EdgeS000G033082F04LogP5_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F04LogP5 := by
  have hBridge1 : q11EdgeS000G033082F04LogP5 = N3.frac (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049) (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP4 = N3.frac (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961) (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149278202923586926745956511719717399181020897949993032289588230126617165001536131833992961 : Int) * (19656179051447119785409 : Int) * (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 : Int) = (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049 : Int) * 717258778917899658212668274331467093561305946976846988370775558550386471755661206646975813850881 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP4 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049) (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049 : Int) * 660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 = (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049 : Int) * 660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP4 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 4 q11EdgeS000G033082F04LogP4 q11EdgeS000G033082F04LogP5 q11EdgeS000G033082F04LogP4_exact hBridge19
theorem q11EdgeS000G033082F04LogP6_exact : (q11EdgeS000G033082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F04LogP6 := by
  have hBridge1 : q11EdgeS000G033082F04LogP6 = N3.frac (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041) (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721) := rfl
  have hBridge2 : q11EdgeS000G033082F04LogP5 = N3.frac (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049) (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649) := rfl
  have hBridge3 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hInt4 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge8 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge10 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge9.trans hBridge8
  have hInt11 : (660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2934239085144281541338777327733355003600753768153803543123516107041345293599390073089489430110634877333936506049 : Int) * (19656179051447119785409 : Int) * (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 : Int) = (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041 : Int) * 660077365331926244114424300640104154060997849496486483036237060845457950848018726858716972740976771226524478724092691649 * 920277847735456396488129 := rfl
  have hBridge15 : (q11EdgeS000G033082F04LogP5 * (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041) (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041 : Int) * 607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 = (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041 : Int) * 607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 := rfl
  have hBridge19 : (q11EdgeS000G033082F04LogP5 * (q11EdgeS000G033082F04LogY ^ 2)) = q11EdgeS000G033082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04LogY ^ 2) 5 q11EdgeS000G033082F04LogP5 q11EdgeS000G033082F04LogP6 q11EdgeS000G033082F04LogP5_exact hBridge19
def q11EdgeS000G033082F04LogPositive : QI := ⟨((4249041640081 : Rat) / 1099511627776), ((4249041640145 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082F04LogPositive_exact : logPos q11EdgeS000G033082F04LogArgument q11EdgeS000G033082F04LogK = q11EdgeS000G033082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082F04LogArgument q11EdgeS000G033082F04LogK q11EdgeS000G033082F04LogDown q11EdgeS000G033082F04LogUp q11EdgeS000G033082F04LogY q11EdgeS000G033082F04LogH0 q11EdgeS000G033082F04LogP6 q11EdgeS000G033082F04LogPositive
    q11EdgeS000G033082F04LogDown_exact q11EdgeS000G033082F04LogUp_exact q11EdgeS000G033082F04LogY_exact q11EdgeS000G033082F04LogH0_exact q11EdgeS000G033082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04LogDown = N3.frac (409555317985) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082F04LogUp = N3.frac (819110635971) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F04LogY = N3.frac (-140200495903) (959311131873) := rfl
  have hBridge7 : q11EdgeS000G033082F04LogH0 = N3.frac (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412) (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985) := rfl
  have hBridge8 : q11EdgeS000G033082F04LogP6 = N3.frac (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041) (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409555317985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409555317984 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959311131873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959311131872 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140200495903 : Int) * 1 < (0 : Int) * 959311131873 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140200495902 rfl
  have hBridge16 : q11EdgeS000G033082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082F04LogY) = N3.frac (140200495903) (959311131873) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140200495903) (959311131873))
  have hInt18 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140200495903 : Int) * (28440294283042279371061687549036451343823279171930707904351090724806693620782284768906382173893897666362574573106240906412 : Int) * (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) = (-3987343362109783411338315541978951108227354495900296446143864811036842149447462951398038535761563633329567397349313502183146612430036 : Int) * 959311131873 * 28236642850310178220450372860715566590387130228460810663216807602833479008498578871178448278364006324690213812086187364985 := rfl
  have hBridge22 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0) = N3.frac (-3987343362109783411338315541978951108227354495900296446143864811036842149447462951398038535761563633329567397349313502183146612430036) (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3987343362109783411338315541978951108227354495900296446143864811036842149447462951398038535761563633329567397349313502183146612430036 : Int) * (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) = (-7974686724219566822676631083957902216454708991800592892287729622073684298894925902796077071523127266659134794698627004366293224860072 : Int) * 1 * 27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) = N3.frac (-7974686724219566822676631083957902216454708991800592892287729622073684298894925902796077071523127266659134794698627004366293224860072) (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582737937925524448948083570614277271313336883304603681707020383723507490696540285826724406416711128459166008833639379039160117838560270601359047512900462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140200495903 : Int) * (57675928837350388495397677045913007817069737938975689597441609186995695350267656922603812375119647227805718251046789308116860110439041 : Int) * (582737937925524448948083570614277271313336883304603681707020383723507490696540285826724406416711128459166008833639379039160117838560270601359047512900462433 : Int) = (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 959311131873 * 607454577106555644806815540533874306131932721263740257845267448089882539384475075942882669541936710780285171446061772389408656348225478485934721 := rfl
  have hBridge32 : ((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) = N3.frac (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023) (582737937925524448948083570614277271313336883304603681707020383723507490696540285826724406416711128459166008833639379039160117838560270601359047512900462433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959311131873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140200495903 : Int) * (-140200495903 : Int) * (920277847735456396488129 : Int) = (19656179051447119785409 : Int) * 959311131873 * 959311131873 := rfl
  have hBridge37 : (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) = N3.frac (19656179051447119785409) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082F04LogY ^ 2) = (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogY) := pow_two q11EdgeS000G033082F04LogY
  have hBridge39 : (q11EdgeS000G033082F04LogY ^ 2) = N3.frac (19656179051447119785409) (920277847735456396488129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920277847735456396488129 - (19656179051447119785409 : Int) * 1) * (920277847735456396488129 : Int) = (900621668684009276702720 : Int) * 1 * 920277847735456396488129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2)) = N3.frac (900621668684009276702720) (920277847735456396488129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (582737937925524448948083570614277271313336883304603681707020383723507490696540285826724406416711128459166008833639379039160117838560270601359047512900462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920277847735456396488129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570291260787613079212311687034863797253507751430736151332820024996157170525138945920140588043342135018389794407084655788153516977019557530319465932589629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900621668684009276702720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 920277847735456396488129 * (570291260787613079212311687034863797253507751430736151332820024996157170525138945920140588043342135018389794407084655788153516977019557530319465932589629440 : Int) = (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 582737937925524448948083570614277271313336883304603681707020383723507490696540285826724406416711128459166008833639379039160117838560270601359047512900462433 * (900621668684009276702720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))) = N3.frac (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023) (570291260787613079212311687034863797253507751430736151332820024996157170525138945920140588043342135018389794407084655788153516977019557530319465932589629440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570291260787613079212311687034863797253507751430736151332820024996157170525138945920140588043342135018389794407084655788153516977019557530319465932589629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * (285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 : Int) = (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 1 * 570291260787613079212311687034863797253507751430736151332820024996157170525138945920140588043342135018389794407084655788153516977019557530319465932589629440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2)))) = N3.frac (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023) (285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G033082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G033082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819110635971 : Int) * 549755813888 - (409555317985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819110635970 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409555317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819110635970 : Int) = (1 : Int) * 1099511627776 * (409555317985 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) / q11EdgeS000G033082F04LogDown) = N3.frac (1) (819110635970) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7974686724219566822676631083957902216454708991800592892287729622073684298894925902796077071523127266659134794698627004366293224860072 : Int) * 285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 - (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905) * (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) = (-587632554449235881446877495263911737858629547219499859505682093320944416948600897241320737857472187412965735090820980844025930057945777313889881403252026457 : Int) * 27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 * 285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) = N3.frac (-587632554449235881446877495263911737858629547219499859505682093320944416948600897241320737857472187412965735090820980844025930057945777313889881403252026457) (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-587632554449235881446877495263911737858629547219499859505682093320944416948600897241320737857472187412965735090820980844025930057945777313889881403252026457 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040) * (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Int) = (735624200374783005252171922191544407156292682328307766671751521746635920627579383324114002277143085740966174327585076966817838489746461709551469624320837028343626416987383 : Int) * 1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogK : Rat) * L2.lo)) = N3.frac (735624200374783005252171922191544407156292682328307766671751521746635920627579383324114002277143085740966174327585076966817838489746461709551469624320837028343626416987383) (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7974686724219566822676631083957902216454708991800592892287729622073684298894925902796077071523127266659134794698627004366293224860072 : Int) * 285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 + (8086193824662662695624460355031243795351492767378644833422712048103117146833836784330925384990142800296780909335857709853942050558832895251749023 : Int) * 27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905) * (399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608 : Int) = (-117526510867205833580320043505033858577638426816915792152476213130605289655031451437129404575367846404620747177333209622664784423998117721213244173945508027 : Int) * 27087725813024709977792600104837931162534781260716993355953663508671856589581157483222159875281163084041499758158778528532911717666905 * 285145630393806539606155843517431898626753875715368075666410012498078585262569472960070294021671067509194897203542327894076758488509778765159732966294814720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) = N3.frac (-117526510867205833580320043505033858577638426816915792152476213130605289655031451437129404575367846404620747177333209622664784423998117721213244173945508027) (399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819110635970 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-117526510867205833580320043505033858577638426816915792152476213130605289655031451437129404575367846404620747177333209622664784423998117721213244173945508027 : Int) * 819110635970 + (1 : Int) * 399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608) * (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) = (-587632554333592354942392408916004406933888679198154581850274853059508060039636772814957443841949030171056970951085639866137874663180225893203242818076398503 : Int) * 399203882551329155448618180924404658077455426001515305932974017497310019367597262144098411630339494512872856084959259051707461883913690271223626152812740608 * 819110635970 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) / q11EdgeS000G033082F04LogDown)) = N3.frac (-587632554333592354942392408916004406933888679198154581850274853059508060039636772814957443841949030171056970951085639866137874663180225893203242818076398503) (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-587632554333592354942392408916004406933888679198154581850274853059508060039636772814957443841949030171056970951085639866137874663180225893203242818076398503 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040) * (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Int) = (735624200385811631361911340490689839207779595384593378529903043719433487621955884879679130088246055397551077709757234808812528533893412354257991845093870042844884197499657 : Int) * 1996019412756645777243090904622023290387277130007576529664870087486550096837986310720492058151697472564364280424796295258537309419568451356118130764063703040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) / q11EdgeS000G033082F04LogDown)) + ((q11EdgeS000G033082F04LogK : Rat) * L2.hi)) = N3.frac (735624200385811631361911340490689839207779595384593378529903043719433487621955884879679130088246055397551077709757234808812528533893412354257991845093870042844884197499657) (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249041640081 : Int) * 190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 ≤ (735624200374783005252171922191544407156292682328307766671751521746635920627579383324114002277143085740966174327585076966817838489746461709551469624320837028343626416987383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2137081045616906190322759145474254923078548054553590890226646435757181863785923561340298570805861443169074016960594504381725949281431476276608455091330816632020384350208 rfl
  have hInt115 : (735624200374783005252171922191544407156292682328307766671751521746635920627579383324114002277143085740966174327585076966817838489746461709551469624320837028343626416987383 : Int) * 1099511627776 < ((4249041640081 : Int)+1) * 190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188218163853812966059575283974149243076806737323671404690911019073137747720525209892075768376339359557918522916861684019877584717715376705115882958412669183367979615649791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogK : Rat) * L2.lo))) = N3.frac (4249041640081) 1099511627776 := root129_rdn_cert (4249041640081 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249041640145 : Int)-1) * 190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 < (735624200385811631361911340490689839207779595384593378529903043719433487621955884879679130088246055397551077709757234808812528533893412354257991845093870042844884197499657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135859298434017175731501347294372696608285771750686808041037397894695681615794307163442093959859773254447554704142108664640158636483400814621620223205485867067337271672831 rfl
  have hInt119 : (735624200385811631361911340490689839207779595384593378529903043719433487621955884879679130088246055397551077709757234808812528533893412354257991845093870042844884197499657 : Int) * 1099511627776 ≤ (4249041640145 : Int) * 190355244899429872249898043119623497999885285378224995581137665508894929584311133453416066947145221001087596933822278524259310666996808181392491413504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54495946465412696518396695825250801391599513627538187540100267614199247968516826289973972987285447746640042229680169859619152030513407366770871190298514132932662728327168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) / q11EdgeS000G033082F04LogDown)) + ((q11EdgeS000G033082F04LogK : Rat) * L2.hi))) = N3.frac (4249041640145) 1099511627776 := root129_rup_cert (4249041640145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082F04LogPositive.lo = N3.frac (4249041640081) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G033082F04LogPositive.hi = N3.frac (4249041640145) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249041640081 : Int) * 1099511627776 = (4249041640081 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogK : Rat) * L2.lo))) = q11EdgeS000G033082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249041640145 : Int) * 1099511627776 = (4249041640145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082F04LogY * q11EdgeS000G033082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F04LogY) * q11EdgeS000G033082F04LogP6) / ((1 : Rat) - (q11EdgeS000G033082F04LogY ^ 2))))) + ((q11EdgeS000G033082F04LogUp - q11EdgeS000G033082F04LogDown) / q11EdgeS000G033082F04LogDown)) + ((q11EdgeS000G033082F04LogK : Rat) * L2.hi))) = q11EdgeS000G033082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082F04LogValue : QI := ⟨((4249041640081 : Rat) / 1099511627776), ((4249041640145 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082F04LogValue_exact : logI q11EdgeS000G033082F04LogArgument = q11EdgeS000G033082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082F04LogArgument q11EdgeS000G033082F04LogK q11EdgeS000G033082F04LogPositive q11EdgeS000G033082F04LogValue q11EdgeS000G033082F04LogK_exact q11EdgeS000G033082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04LogArgument = N3.frac (74596119528541890255261689619669128536757321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (74596119528541890255261689619669128536757321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74596119528541890255261689619669128536757320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F04LogPositive.lo = N3.frac (4249041640081) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G033082F04LogPositive.hi = N3.frac (4249041640145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G033082F04LogValue.lo = N3.frac (4249041640081) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G033082F04LogValue.hi = N3.frac (4249041640145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249041640081 : Int) * 1099511627776 = (4249041640081 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G033082F04LogPositive.lo = q11EdgeS000G033082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249041640145 : Int) * 1099511627776 = (4249041640145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G033082F04LogPositive.hi = q11EdgeS000G033082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082F04AtanMagnitude : Rat := ((8636591202859857928861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082F04AtanReduced : Rat := ((73565774825000000000 : Rat) / 8636591202859857928861)
def q11EdgeS000G033082F04AtanRatio : Rat := ((73565774825000000000 : Rat) / 8636591202859857928861)
def q11EdgeS000G033082F04AtanDown : Rat := ((4682774889 : Rat) / 549755813888)
def q11EdgeS000G033082F04AtanUp : Rat := ((9365549779 : Rat) / 1099511627776)
def q11EdgeS000G033082F04AtanIndex : Nat := 0
theorem q11EdgeS000G033082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082F04AtanArgument = q11EdgeS000G033082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082F04AtanArgument = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (8636591202859857928861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636591202859857928861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082F04AtanMagnitude = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8636591202859857928861 : Int) * 73565774825000000000 = (8636591202859857928861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082F04AtanArgument = q11EdgeS000G033082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082F04AtanMagnitude = q11EdgeS000G033082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G033082F04AtanMagnitude = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (8636591202859857928861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8563025428034857928860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (8636591202859857928861 : Int) = (73565774825000000000 : Int) * 1 * (8636591202859857928861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082F04AtanMagnitude) = N3.frac (73565774825000000000) (8636591202859857928861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082F04AtanReduced = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hInt14 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 8636591202859857928861 = (73565774825000000000 : Int) * 8636591202859857928861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082F04AtanMagnitude) = q11EdgeS000G033082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082F04AtanIndex_exact : atIdx q11EdgeS000G033082F04AtanReduced = q11EdgeS000G033082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G033082F04AtanReduced = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8636591202859857928861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8636591202859857928860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 8636591202859857928861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8048065004259857928860 rfl
  have hBridge13 : q11EdgeS000G033082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082F04AtanIndex]
theorem q11EdgeS000G033082F04AtanRatio_exact : (q11EdgeS000G033082F04AtanReduced - (q11EdgeS000G033082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082F04AtanReduced * ((q11EdgeS000G033082F04AtanIndex : Rat) / 4)) = q11EdgeS000G033082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G033082F04AtanReduced = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 8636591202859857928861) * (8636591202859857928861 : Int) = (73565774825000000000 : Int) * 8636591202859857928861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082F04AtanReduced - ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (8636591202859857928861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8636591202859857928861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082F04AtanReduced * ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082F04AtanReduced * ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (8636591202859857928861 : Int) = (73565774825000000000 : Int) * 8636591202859857928861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F04AtanReduced - ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F04AtanReduced * ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (8636591202859857928861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082F04AtanRatio = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hInt35 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8636591202859857928861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 8636591202859857928861 = (73565774825000000000 : Int) * 8636591202859857928861 := rfl
  have hBridge38 : ((q11EdgeS000G033082F04AtanReduced - ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F04AtanReduced * ((q11EdgeS000G033082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082F04AtanDown_exact : rdn q11EdgeS000G033082F04AtanRatio = q11EdgeS000G033082F04AtanDown := by
  have hBridge1 : q11EdgeS000G033082F04AtanRatio = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hInt2 : 0 < (8636591202859857928861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9365549778 : Int) * 8636591202859857928861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3817536148444321657142 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((9365549778 : Int)+1) * 8636591202859857928861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4819055054415536271718 rfl
  have hBridge5 : (rdn q11EdgeS000G033082F04AtanRatio) = N3.frac (9365549778) 1099511627776 := root129_rdn_cert (9365549778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9365549778 : Int) * 549755813888 = (4682774889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082F04AtanRatio) = q11EdgeS000G033082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082F04AtanUp_exact : rup q11EdgeS000G033082F04AtanRatio = q11EdgeS000G033082F04AtanUp := by
  have hBridge1 : q11EdgeS000G033082F04AtanRatio = N3.frac (73565774825000000000) (8636591202859857928861) := rfl
  have hInt2 : 0 < (8636591202859857928861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9365549779 : Int)-1) * 8636591202859857928861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817536148444321657141 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (9365549779 : Int) * 8636591202859857928861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4819055054415536271719 rfl
  have hBridge5 : (rup q11EdgeS000G033082F04AtanRatio) = N3.frac (9365549779) 1099511627776 := root129_rup_cert (9365549779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F04AtanUp = N3.frac (9365549779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9365549779 : Int) * 1099511627776 = (9365549779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082F04AtanRatio) = q11EdgeS000G033082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082F04AtanH0 : Rat := ((970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G033082F04AtanH1 : Rat := ((3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G033082F04AtanH2 : Rat := ((2125627714775907940849094844220578361058551699330832291091499905166216013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G033082F04AtanH3 : Rat := ((1004725677545184350302416630459458618198625639911 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G033082F04AtanH4 : Rat := ((3324348648514280789781095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F04AtanP1 : Rat := ((21928380661048962321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082F04AtanP2 : Rat := ((480853878415866125746870545670877707041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082F04AtanP3 : Rat := ((10544346888244867789341762863701636622376470608744885402161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082F04AtanP4 : Rat := ((231220452387580562761381331043347259156207996738766395072200912494589820975681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082F04AtanP5 : Rat := ((5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082F04AtanP6 : Rat := ((111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082F04AtanH6_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 6 0 = q11EdgeS000G033082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082F04AtanH5_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 5 1 = q11EdgeS000G033082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21928380661048962321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH6)) = q11EdgeS000G033082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 5 0 q11EdgeS000G033082F04AtanH6 q11EdgeS000G033082F04AtanH5 q11EdgeS000G033082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1beb2ff881d3ff0f : q11EdgeS000G033082F04AtanH4 = N3.frac (3324348648514280789781095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanH4_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 4 2 = q11EdgeS000G033082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH4 = N3.frac (3324348648514280789781095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1beb2ff881d3ff0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21928380661048962321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-21928380661048962321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH5) = N3.frac (-21928380661048962321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-21928380661048962321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324348648514280789781095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH5)) = N3.frac (3324348648514280789781095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324348648514280789781095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324348648514280789781095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH5)) = q11EdgeS000G033082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 4 1 q11EdgeS000G033082F04AtanH5 q11EdgeS000G033082F04AtanH4 q11EdgeS000G033082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99c606d9638b9a61 : q11EdgeS000G033082F04AtanH3 = N3.frac (1004725677545184350302416630459458618198625639911) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanH3_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 3 3 = q11EdgeS000G033082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH3 = N3.frac (1004725677545184350302416630459458618198625639911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c606d9638b9a61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH4 = N3.frac (3324348648514280789781095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1beb2ff881d3ff0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21928380661048962321 : Int) * (3324348648514280789781095 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-8099731401629423230956004712279687832569055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH4) = N3.frac (-8099731401629423230956004712279687832569055) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-8099731401629423230956004712279687832569055 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004725677545184350302416630459458618198625639911 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH4)) = N3.frac (1004725677545184350302416630459458618198625639911) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004725677545184350302416630459458618198625639911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004725677545184350302416630459458618198625639911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH4)) = q11EdgeS000G033082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 3 2 q11EdgeS000G033082F04AtanH4 q11EdgeS000G033082F04AtanH3 q11EdgeS000G033082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1c7ea2bbeca9549 : q11EdgeS000G033082F04AtanH2 = N3.frac (2125627714775907940849094844220578361058551699330832291091499905166216013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanH2_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 2 4 = q11EdgeS000G033082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH2 = N3.frac (2125627714775907940849094844220578361058551699330832291091499905166216013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1c7ea2bbeca9549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH3 = N3.frac (1004725677545184350302416630459458618198625639911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c606d9638b9a61
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21928380661048962321 : Int) * (1004725677545184350302416630459458618198625639911 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-22032007117141136161992272149095659277972819529353579711511152793431 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH3) = N3.frac (-22032007117141136161992272149095659277972819529353579711511152793431) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-22032007117141136161992272149095659277972819529353579711511152793431 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125627714775907940849094844220578361058551699330832291091499905166216013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH3)) = N3.frac (2125627714775907940849094844220578361058551699330832291091499905166216013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125627714775907940849094844220578361058551699330832291091499905166216013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125627714775907940849094844220578361058551699330832291091499905166216013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH3)) = q11EdgeS000G033082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 2 3 q11EdgeS000G033082F04AtanH3 q11EdgeS000G033082F04AtanH2 q11EdgeS000G033082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e12fdbe82d608886 : q11EdgeS000G033082F04AtanH1 = N3.frac (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanH1_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 1 5 = q11EdgeS000G033082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH1 = N3.frac (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e12fdbe82d608886
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH2 = N3.frac (2125627714775907940849094844220578361058551699330832291091499905166216013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1c7ea2bbeca9549
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21928380661048962321 : Int) * (2125627714775907940849094844220578361058551699330832291091499905166216013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-46611573673281719305328977749027640545193593524794712161102900797763772668745942419783846173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH2) = N3.frac (-46611573673281719305328977749027640545193593524794712161102900797763772668745942419783846173) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-46611573673281719305328977749027640545193593524794712161102900797763772668745942419783846173 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH2)) = N3.frac (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH2)) = q11EdgeS000G033082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 1 4 q11EdgeS000G033082F04AtanH2 q11EdgeS000G033082F04AtanH1 q11EdgeS000G033082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2fe8e9e3264a8312 : q11EdgeS000G033082F04AtanH0 = N3.frac (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanH0_exact : hsum (-q11EdgeS000G033082F04AtanDown ^ 2) 0 6 = q11EdgeS000G033082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge8 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (-21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F04AtanH0 = N3.frac (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fe8e9e3264a8312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F04AtanH1 = N3.frac (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e12fdbe82d608886
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21928380661048962321 : Int) * (3212184418519411333443972125860805901930088017294860445666684734311491843156785214355710974518441 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-23479334227594621914002588884729425305499951277455148940170738429550325386835217687674012093176327847062365242887187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH1) = N3.frac (-23479334227594621914002588884729425305499951277455148940170738429550325386835217687674012093176327847062365242887187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-23479334227594621914002588884729425305499951277455148940170738429550325386835217687674012093176327847062365242887187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH1)) = N3.frac (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F04AtanDown ^ 2)) * q11EdgeS000G033082F04AtanH1)) = q11EdgeS000G033082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F04AtanDown ^ 2) 0 5 q11EdgeS000G033082F04AtanH1 q11EdgeS000G033082F04AtanH0 q11EdgeS000G033082F04AtanH1_exact hBridge33
theorem q11EdgeS000G033082F04AtanP0_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04b6be3c3bcee8d1 : q11EdgeS000G033082F04AtanP1 = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP1_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP1 = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04b6be3c3bcee8d1
  have hBridge2 : q11EdgeS000G033082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP0 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21928380661048962321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (21928380661048962321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP0 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 0 q11EdgeS000G033082F04AtanP0 q11EdgeS000G033082F04AtanP1 q11EdgeS000G033082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3aba7aa355cb326 : q11EdgeS000G033082F04AtanP2 = N3.frac (480853878415866125746870545670877707041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP2_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP2 = N3.frac (480853878415866125746870545670877707041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3aba7aa355cb326
  have hBridge2 : q11EdgeS000G033082F04AtanP1 = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04b6be3c3bcee8d1
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21928380661048962321 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (480853878415866125746870545670877707041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP1 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (480853878415866125746870545670877707041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480853878415866125746870545670877707041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (480853878415866125746870545670877707041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP1 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 1 q11EdgeS000G033082F04AtanP1 q11EdgeS000G033082F04AtanP2 q11EdgeS000G033082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d6c6215a8418ad5 : q11EdgeS000G033082F04AtanP3 = N3.frac (10544346888244867789341762863701636622376470608744885402161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP3_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP3 = N3.frac (10544346888244867789341762863701636622376470608744885402161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d6c6215a8418ad5
  have hBridge2 : q11EdgeS000G033082F04AtanP2 = N3.frac (480853878415866125746870545670877707041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3aba7aa355cb326
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480853878415866125746870545670877707041 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10544346888244867789341762863701636622376470608744885402161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP2 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (10544346888244867789341762863701636622376470608744885402161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10544346888244867789341762863701636622376470608744885402161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10544346888244867789341762863701636622376470608744885402161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP2 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 2 q11EdgeS000G033082F04AtanP2 q11EdgeS000G033082F04AtanP3 q11EdgeS000G033082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b678a06f496687e0 : q11EdgeS000G033082F04AtanP4 = N3.frac (231220452387580562761381331043347259156207996738766395072200912494589820975681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP4_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP4 = N3.frac (231220452387580562761381331043347259156207996738766395072200912494589820975681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b678a06f496687e0
  have hBridge2 : q11EdgeS000G033082F04AtanP3 = N3.frac (10544346888244867789341762863701636622376470608744885402161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d6c6215a8418ad5
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10544346888244867789341762863701636622376470608744885402161 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (231220452387580562761381331043347259156207996738766395072200912494589820975681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP3 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (231220452387580562761381331043347259156207996738766395072200912494589820975681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231220452387580562761381331043347259156207996738766395072200912494589820975681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (231220452387580562761381331043347259156207996738766395072200912494589820975681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP3 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 3 q11EdgeS000G033082F04AtanP3 q11EdgeS000G033082F04AtanP4 q11EdgeS000G033082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5b0639166993cda : q11EdgeS000G033082F04AtanP5 = N3.frac (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP5_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP5 = N3.frac (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5b0639166993cda
  have hBridge2 : q11EdgeS000G033082F04AtanP4 = N3.frac (231220452387580562761381331043347259156207996738766395072200912494589820975681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b678a06f496687e0
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231220452387580562761381331043347259156207996738766395072200912494589820975681 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP4 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP4 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 4 q11EdgeS000G033082F04AtanP4 q11EdgeS000G033082F04AtanP5 q11EdgeS000G033082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ca82b56d029dbca : q11EdgeS000G033082F04AtanP6 = N3.frac (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanP6_exact : (q11EdgeS000G033082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G033082F04AtanP6 = N3.frac (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ca82b56d029dbca
  have hBridge2 : q11EdgeS000G033082F04AtanP5 = N3.frac (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5b0639166993cda
  have hBridge3 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4682774889 : Int) * (4682774889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21928380661048962321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F04AtanDown ^ 2) = (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanDown) := pow_two q11EdgeS000G033082F04AtanDown
  have hBridge10 : (q11EdgeS000G033082F04AtanDown ^ 2) = N3.frac (21928380661048962321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5070290096574813979047737073224658389522298247197192531777026621632454616664628409283084826315601 : Int) * (21928380661048962321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F04AtanP5 * (q11EdgeS000G033082F04AtanDown ^ 2)) = N3.frac (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F04AtanP5 * (q11EdgeS000G033082F04AtanDown ^ 2)) = q11EdgeS000G033082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F04AtanDown ^ 2) 5 q11EdgeS000G033082F04AtanP5 q11EdgeS000G033082F04AtanP6 q11EdgeS000G033082F04AtanP5_exact hBridge19
def q11EdgeS000G033082F04AtanSeries : QI := ⟨((1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Rat) / (385 * 2 ^ 507)), ((1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G033082F04AtanShifted : QI := ⟨((1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Rat) / (385 * 2 ^ 507)), ((1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G033082F04AtanPositive : QI := ⟨((4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS000G033082F04AtanValue : QI := ⟨((1717743502895 : Rat) / 1099511627776), ((1717743502897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5137dba1d2281aec : q11EdgeS000G033082F04AtanSeries.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91480f2f6ab779dc : q11EdgeS000G033082F04AtanSeries.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanSeries_exact : atser q11EdgeS000G033082F04AtanRatio = q11EdgeS000G033082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082F04AtanRatio q11EdgeS000G033082F04AtanDown q11EdgeS000G033082F04AtanUp q11EdgeS000G033082F04AtanH0 q11EdgeS000G033082F04AtanP6 q11EdgeS000G033082F04AtanSeries
    q11EdgeS000G033082F04AtanDown_exact q11EdgeS000G033082F04AtanUp_exact q11EdgeS000G033082F04AtanH0_exact q11EdgeS000G033082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04AtanDown = N3.frac (4682774889) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082F04AtanUp = N3.frac (9365549779) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F04AtanH0 = N3.frac (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fe8e9e3264a8312
  have hBridge7 : q11EdgeS000G033082F04AtanP6 = N3.frac (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ca82b56d029dbca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4682774889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4682774889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4682774889 : Int) * (970841953344932373168641545478653914731859275672991150749305778742185034124304434247559846508271145061628251315917059053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (4546234320311358872477291991409592037427897784403211536248062634876494082788900909285824858753626448897869132715157610140118520117 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) = N3.frac (4546234320311358872477291991409592037427897784403211536248062634876494082788900909285824858753626448897869132715157610140118520117) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4682774889 : Int) * (111183251299639226369094473874869762514034996141296247970749984824926951543902719719833455665322606630128554703469921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (520646137263327184000582247929906652046116589997673965907345235435298989949107436962841221451667490411590906807271787225613769 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) = N3.frac (520646137263327184000582247929906652046116589997673965907345235435298989949107436962841221451667490411590906807271787225613769) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (520646137263327184000582247929906652046116589997673965907345235435298989949107436962841221451667490411590906807271787225613769 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (40049702866409783384660172917685127080470506922897997377488095033484537688392879766372401650128268493199300523636291325047213 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat)) = N3.frac (40049702866409783384660172917685127080470506922897997377488095033484537688392879766372401650128268493199300523636291325047213) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((4546234320311358872477291991409592037427897784403211536248062634876494082788900909285824858753626448897869132715157610140118520117 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (40049702866409783384660172917685127080470506922897997377488095033484537688392879766372401650128268493199300523636291325047213 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) - ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat))) = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((4546234320311358872477291991409592037427897784403211536248062634876494082788900909285824858753626448897869132715157610140118520117 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (40049702866409783384660172917685127080470506922897997377488095033484537688392879766372401650128268493199300523636291325047213 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1374015012960641527056597583820501976535470798450387548082723036806521085085764206641712435418801391359796919520460393831993574520232304500702767498212653 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) + ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat))) = N3.frac (1374015012960641527056597583820501976535470798450387548082723036806521085085764206641712435418801391359796919520460393831993574520232304500702767498212653) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9365549779 : Int) * 549755813888 - (4682774889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082F04AtanUp - q11EdgeS000G033082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((1374015012960641527056597583820501976535470798450387548082723036806521085085764206641712435418801391359796919520460393831993574520232304500702767498212653 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) + ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F04AtanUp - q11EdgeS000G033082F04AtanDown)) = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082F04AtanSeries.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5137dba1d2281aec
  have hBridge52 : q11EdgeS000G033082F04AtanSeries.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91480f2f6ab779dc
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) - ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat))) = q11EdgeS000G033082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanH0) + ((q11EdgeS000G033082F04AtanDown * q11EdgeS000G033082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F04AtanUp - q11EdgeS000G033082F04AtanDown)) = q11EdgeS000G033082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e0238d0ea32162f : q11EdgeS000G033082F04AtanShifted.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81625fbd1b700c03 : q11EdgeS000G033082F04AtanShifted.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanShifted_exact : atanS q11EdgeS000G033082F04AtanReduced = q11EdgeS000G033082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082F04AtanReduced q11EdgeS000G033082F04AtanRatio q11EdgeS000G033082F04AtanIndex q11EdgeS000G033082F04AtanSeries q11EdgeS000G033082F04AtanShifted
    q11EdgeS000G033082F04AtanIndex_exact q11EdgeS000G033082F04AtanRatio_exact q11EdgeS000G033082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04AtanSeries.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5137dba1d2281aec
  have hBridge5 : q11EdgeS000G033082F04AtanSeries.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91480f2f6ab779dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082F04AtanSeries.lo) = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082F04AtanSeries.hi) = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082F04AtanShifted.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e0238d0ea32162f
  have hBridge17 : q11EdgeS000G033082F04AtanShifted.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81625fbd1b700c03
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082F04AtanSeries.lo) = q11EdgeS000G033082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082F04AtanSeries.hi) = q11EdgeS000G033082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d11400f537a377e3 : q11EdgeS000G033082F04AtanPositive.lo = N3.frac (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab16fb2bcadfad3d : q11EdgeS000G033082F04AtanPositive.hi = N3.frac (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F04AtanPositive_exact : atanP q11EdgeS000G033082F04AtanMagnitude = q11EdgeS000G033082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082F04AtanMagnitude q11EdgeS000G033082F04AtanReduced q11EdgeS000G033082F04AtanShifted q11EdgeS000G033082F04AtanPositive
    q11EdgeS000G033082F04AtanReduced_exact q11EdgeS000G033082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04AtanMagnitude = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (8636591202859857928861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8563025428034857928860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082F04AtanShifted.lo = N3.frac (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e0238d0ea32162f
  have hBridge24 : q11EdgeS000G033082F04AtanShifted.hi = N3.frac (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81625fbd1b700c03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (1374015013107354563173743214811946670562615455153660287941855592114232929501751525909975346032365581994494723340838002289237416050352845349888068992709933 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F04AtanShifted.hi) = N3.frac (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (1374015012960641527056597552982230769399937592262054401465175184844230754454306225975879259635707371297279499413711123233226834756770901300758447211858643 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F04AtanShifted.lo) = N3.frac (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082F04AtanPositive.lo = N3.frac (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d11400f537a377e3
  have hBridge46 : q11EdgeS000G033082F04AtanPositive.hi = N3.frac (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab16fb2bcadfad3d
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F04AtanShifted.hi) = q11EdgeS000G033082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F04AtanShifted.lo) = q11EdgeS000G033082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082F04AtanValue_exact : atanI q11EdgeS000G033082F04AtanArgument = q11EdgeS000G033082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082F04AtanArgument q11EdgeS000G033082F04AtanMagnitude q11EdgeS000G033082F04AtanPositive q11EdgeS000G033082F04AtanValue
    q11EdgeS000G033082F04AtanMagnitude_exact q11EdgeS000G033082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04AtanArgument = N3.frac (8636591202859857928861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (8636591202859857928861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636591202859857928861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F04AtanPositive.lo = N3.frac (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d11400f537a377e3
  have hBridge10 : q11EdgeS000G033082F04AtanPositive.hi = N3.frac (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab16fb2bcadfad3d
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1717743502895 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1682821792578795486511303217161590305779796415335900432961466505314421027670850602039952566651737593166212280699619517517890940094684606413665420048988596087190284402688 rfl
  have hInt13 : (4806811610799915865787941677963177324672250339080922663176310657250752360124622766675304917811543560323077870987847143087998841458600329409730686947501429752229331457863 : Int) * 1099511627776 < ((1717743502895 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1393973578612646456738399012522554405166021914074695133325318594092345358109910393150621128527640093608913142613638850007862584734821927584214177416611403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS000G033082F04AtanPositive.lo) = N3.frac (1717743502895) 1099511627776 := root129_rdn_cert (1717743502895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1717743502897 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1682821809493657567798546940743971218959101653640626140898781948706612661797162768530448982703209873873130767511126287070725860733849496616646078198371001796497785225215 rfl
  have hInt17 : (4806811610802714194891863741935942775301178100238720024885578483472504781297263153123840521407864094476452599661328696420861486803575090333989887115991981716957498976441 : Int) * 1099511627776 ≤ (1717743502897 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1393973561697784375451155288940173491986716675769969425388003150700153723983598226660124712476167812901994655802132080455027664095657037381233519267228998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS000G033082F04AtanPositive.hi) = N3.frac (1717743502897) 1099511627776 := root129_rup_cert (1717743502897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082F04AtanValue.lo = N3.frac (1717743502895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082F04AtanValue.hi = N3.frac (1717743502897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717743502895 : Int) * 1099511627776 = (1717743502895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082F04AtanPositive.lo) = q11EdgeS000G033082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717743502897 : Int) * 1099511627776 = (1717743502897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082F04AtanPositive.hi) = q11EdgeS000G033082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082F04 : EV := ⟨⟨((897302598713 : Rat) / 137438953472), ((3589210394963 : Rat) / 549755813888)⟩, ⟨((4249041640081 : Rat) / 2199023255552), ((4249041640145 : Rat) / 2199023255552)⟩, ⟨((1717743502895 : Rat) / 1099511627776), ((1717743502897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082F04AtU_exact : edge q11EdgeS000G033082F04U q11EdgeS000G033082Y = q11EdgeS000G033082F04 := by
  refine q11Edge082_exact q11EdgeS000G033082F04U q11EdgeS000G033082Y q11EdgeS000G033082F04LogArgument q11EdgeS000G033082F04AtanArgument q11EdgeS000G033082F04LogValue q11EdgeS000G033082F04AtanValue q11EdgeS000G033082F04
    q11EdgeS000G033082F04LogArgument_exact q11EdgeS000G033082F04AtanArgument_exact q11EdgeS000G033082F04LogValue_exact q11EdgeS000G033082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F04U = N3.frac (8636591202859857928861) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (8636591202859857928861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8636591202859857928861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082F04LogValue.lo = N3.frac (4249041640081) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G033082F04LogValue.hi = N3.frac (4249041640145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249041640081 : Int) * (2199023255552 : Int) = (4249041640081 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) = N3.frac (4249041640081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249041640145 : Int) * (2199023255552 : Int) = (4249041640145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) = N3.frac (4249041640145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082F04AtanValue.lo = N3.frac (1717743502895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082F04AtanValue.hi = N3.frac (1717743502897) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249041640081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050018384529 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050018384529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8636591202859857928861 : Int) * (2050018384529 : Int) * (2750594587073967638866181488640000 : Int) = (17705170745524138876106079024991469 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) - (1 : Rat))) = N3.frac (17705170745524138876106079024991469) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1717743502895 : Int) * (4297804042303074435728408576 : Int) = (394897286690875955057421875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.lo) = N3.frac (394897286690875955057421875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17705170745524138876106079024991469 : Int) * 4297804042303074435728408576 + (394897286690875955057421875 : Int) * 2750594587073967638866181488640000) * (2750594587073967638866181488640000 : Int) = (17957905009006299487342829024991469 : Int) * 2750594587073967638866181488640000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.lo)) = N3.frac (17957905009006299487342829024991469) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249041640145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050018384593 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050018384593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8636591202859857928861 : Int) * (2050018384593 : Int) * (2750594587073967638866181488640000 : Int) = (17705170746076880713089109932438573 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) - (1 : Rat))) = N3.frac (17705170746076880713089109932438573) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1717743502897 : Int) * (4297804042303074435728408576 : Int) = (394897286691335741150078125 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.hi) = N3.frac (394897286691335741150078125) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750594587073967638866181488640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17705170746076880713089109932438573 : Int) * 4297804042303074435728408576 + (394897286691335741150078125 : Int) * 2750594587073967638866181488640000) * (2750594587073967638866181488640000 : Int) = (17957905009559335587425159932438573 : Int) * 2750594587073967638866181488640000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.hi)) = N3.frac (17957905009559335587425159932438573) (2750594587073967638866181488640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750594587073967638866181488640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7178420789704 : Int) * 2750594587073967638866181488640000 ≤ (17957905009006299487342829024991469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241720716153445367093959740882944 rfl
  have hInt80 : (17957905009006299487342829024991469 : Int) * 1099511627776 < ((7178420789704 : Int)+1) * 2750594587073967638866181488640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508873870920522271772221747757055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.lo))) = N3.frac (7178420789704) 1099511627776 := root129_rdn_cert (7178420789704 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750594587073967638866181488640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7178420789926 : Int)-1) * 2750594587073967638866181488640000 < (17957905009559335587425159932438573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429939593221100841108370408603647 rfl
  have hInt84 : (17957905009559335587425159932438573 : Int) * 1099511627776 ≤ (7178420789926 : Int) * 2750594587073967638866181488640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2320654993852866797757811080036352 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.hi))) = N3.frac (7178420789926) 1099511627776 := root129_rup_cert (7178420789926 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082F04.g.lo = N3.frac (897302598713) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7178420789704 : Int) * 137438953472 = (897302598713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.lo))) = q11EdgeS000G033082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082F04.g.hi = N3.frac (3589210394963) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7178420789926 : Int) * 549755813888 = (3589210394963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F04AtanValue.hi))) = q11EdgeS000G033082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082F04.l.lo = N3.frac (4249041640081) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249041640081 : Int) * 2199023255552 = (4249041640081 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.lo) = q11EdgeS000G033082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082F04.l.hi = N3.frac (4249041640145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249041640145 : Int) * 2199023255552 = (4249041640145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F04LogValue.hi) = q11EdgeS000G033082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082F04.a.lo = N3.frac (1717743502895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717743502895 : Int) * 1099511627776 = (1717743502895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082F04AtanValue.lo = q11EdgeS000G033082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082F04.a.hi = N3.frac (1717743502897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717743502897 : Int) * 1099511627776 = (1717743502897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082F04AtanValue.hi = q11EdgeS000G033082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082F04_exact : edge (q11EdgeS000G033082X + frequencyEdge 4) q11EdgeS000G033082Y = q11EdgeS000G033082F04 := by
  rw [q11EdgeS000G033082F04U_exact]
  exact q11EdgeS000G033082F04AtU_exact

end Li2Lean.P0.Q11Data
end
