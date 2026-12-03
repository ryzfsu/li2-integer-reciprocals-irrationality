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
def q11EdgeS000G033082F03U : Rat := ((7385765601025323483861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082F03LogArgument : Rat := ((54554945436514560436777371209756858327467321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082F03AtanArgument : Rat := ((7385765601025323483861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082F03U_exact : q11EdgeS000G033082X + frequencyEdge 3 = q11EdgeS000G033082F03U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 2 + (7 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (7385765601025323483861 : Int) * 1250825601834534445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G033082X + frequencyEdge 3) = N3.frac (7385765601025323483861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082F03U = N3.frac (7385765601025323483861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7385765601025323483861 : Int) * 1250825601834534445000 = (7385765601025323483861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X + frequencyEdge 3) = q11EdgeS000G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082F03LogArgument_exact : q11EdgeS000G033082F03U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082F03LogArgument := by
  have hBridge1 : q11EdgeS000G033082F03U = N3.frac (7385765601025323483861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7385765601025323483861 : Int) * (7385765601025323483861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (54549533513288957832996746209756858327467321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082F03U * q11EdgeS000G033082F03U) = N3.frac (54549533513288957832996746209756858327467321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03U ^ 2) = (q11EdgeS000G033082F03U * q11EdgeS000G033082F03U) := pow_two q11EdgeS000G033082F03U
  have hBridge8 : (q11EdgeS000G033082F03U ^ 2) = N3.frac (54549533513288957832996746209756858327467321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54549533513288957832996746209756858327467321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082F03U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082F03LogArgument = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 = (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082F03U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082F03AtanArgument_exact : q11EdgeS000G033082F03U / q11EdgeS000G033082Y = q11EdgeS000G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G033082F03U = N3.frac (7385765601025323483861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7385765601025323483861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (7385765601025323483861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082F03U / q11EdgeS000G033082Y) = N3.frac (7385765601025323483861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082F03AtanArgument = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7385765601025323483861 : Int) * 73565774825000000000 = (7385765601025323483861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082F03U / q11EdgeS000G033082Y) = q11EdgeS000G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082F03LogK : Int := 5
def q11EdgeS000G033082F03LogDown : Rat := ((599046389199 : Rat) / 549755813888)
def q11EdgeS000G033082F03LogUp : Rat := ((1198092778399 : Rat) / 1099511627776)
def q11EdgeS000G033082F03LogY : Rat := ((49290575311 : Rat) / 1148802203087)
theorem q11EdgeS000G033082F03LogK_exact : logRed q11EdgeS000G033082F03LogArgument = q11EdgeS000G033082F03LogK := by
  have hBridge1 : q11EdgeS000G033082F03LogArgument = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-490062320765605043171304119703977834092919 : Int) * 54554945436514560436777371209756858327467321 + (17088026724361927835741835847995199989564186 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082F03LogArgument.num = (54554945436514560436777371209756858327467321 : Int) ∧ q11EdgeS000G033082F03LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (-490062320765605043171304119703977834092919) (17088026724361927835741835847995199989564186) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54554945436514560436777371209756858327467321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54554945436514560436777371209756858327467321 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54554945436514560436777371209756858327467321 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (54554945436514560436777371209756858327467321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082F03LogArgument / pow2z (5 : Int)) = N3.frac (54554945436514560436777371209756858327467321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50066069958551209572515220156526656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50066069958551209572515220156526656799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54554945436514560436777371209756858327467321 : Int) * 3 ≤ (4 : Int) * 50066069958551209572515220156526656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36599443524661156979728766996836052217598037 rfl
  have hBridge42 : (q11EdgeS000G033082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50066069958551209572515220156526656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50066069958551209572515220156526656799999999 rfl
  have hInt45 : (2 : Int) * 50066069958551209572515220156526656800000000 ≤ (54554945436514560436777371209756858327467321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63532696392441262165301673316217261382401963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54554945436514560436777371209756858327467321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G033082F03LogDown_exact : rdn (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK) = q11EdgeS000G033082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogArgument = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50066069958551209572515220156526656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54554945436514560436777371209756858327467321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK) = N3.frac (54554945436514560436777371209756858327467321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50066069958551209572515220156526656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198092778398 : Int) * 50066069958551209572515220156526656800000000 ≤ (54554945436514560436777371209756858327467321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23727838267882980086286933951215157755908096 rfl
  have hInt18 : (54554945436514560436777371209756858327467321 : Int) * 1099511627776 < ((1198092778398 : Int)+1) * 50066069958551209572515220156526656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26338231690668229486228286205311499044091903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK)) = N3.frac (1198092778398) 1099511627776 := root129_rdn_cert (1198092778398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F03LogDown = N3.frac (599046389199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198092778398 : Int) * 549755813888 = (599046389199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK)) = q11EdgeS000G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F03LogUp_exact : rup (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK) = q11EdgeS000G033082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogArgument = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50066069958551209572515220156526656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54554945436514560436777371209756858327467321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (54554945436514560436777371209756858327467321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK) = N3.frac (54554945436514560436777371209756858327467321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50066069958551209572515220156526656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198092778399 : Int)-1) * 50066069958551209572515220156526656800000000 < (54554945436514560436777371209756858327467321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23727838267882980086286933951215157755908095 rfl
  have hInt18 : (54554945436514560436777371209756858327467321 : Int) * 1099511627776 ≤ (1198092778399 : Int) * 50066069958551209572515220156526656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26338231690668229486228286205311499044091904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK)) = N3.frac (1198092778399) 1099511627776 := root129_rup_cert (1198092778399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F03LogUp = N3.frac (1198092778399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198092778399 : Int) * 1099511627776 = (1198092778399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082F03LogArgument / pow2z q11EdgeS000G033082F03LogK)) = q11EdgeS000G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F03LogY_exact : logCoordinate q11EdgeS000G033082F03LogDown = q11EdgeS000G033082F03LogY := by
  have hBridge1 : q11EdgeS000G033082F03LogDown = N3.frac (599046389199) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599046389199 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49290575311 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082F03LogDown - (1 : Rat)) = N3.frac (49290575311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599046389199 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148802203087 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082F03LogDown + (1 : Rat)) = N3.frac (1148802203087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49290575311 : Int) * 549755813888 * (1148802203087 : Int) = (49290575311 : Int) * 549755813888 * (1148802203087 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082F03LogDown - (1 : Rat)) / (q11EdgeS000G033082F03LogDown + (1 : Rat))) = N3.frac (49290575311) (1148802203087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082F03LogDown = ((q11EdgeS000G033082F03LogDown - (1 : Rat)) / (q11EdgeS000G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082F03LogDown = N3.frac (49290575311) (1148802203087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt23 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49290575311 : Int) * 1148802203087 = (49290575311 : Int) * 1148802203087 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082F03LogDown = q11EdgeS000G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082F03LogH0 : Rat := ((1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276 : Rat) / 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255)
def q11EdgeS000G033082F03LogH1 : Rat := ((501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301 : Rat) / 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895)
def q11EdgeS000G033082F03LogH2 : Rat := ((227865340279721496948671786834441176018847528042541887706904140615798118816 : Rat) / 1137828368535824245766035715825754516121167767460985221572160559448366869455)
def q11EdgeS000G033082F03LogH3 : Rat := ((24668373869837108715750262427496462604289713413785 : Rat) / 172431352076905029224538193923492274218573260850339)
def q11EdgeS000G033082F03LogH4 : Rat := ((14539077567323396980345748 : Rat) / 130654903679936934440627331)
def q11EdgeS000G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F03LogP1 : Rat := ((2429560814489362746721 : Rat) / 1319746501817544792329569)
def q11EdgeS000G033082F03LogP2 : Rat := ((5902765751302215702768973079666321596251841 : Rat) / 1741730829059646759843820140641336103217911725761)
def q11EdgeS000G033082F03LogP3 : Rat := ((14341128366473726404130867748258437137337419659458896090212963361 : Rat) / 2298643168759240900537445890557079830547813671638353982974061736259327009)
def q11EdgeS000G033082F03LogP4 : Rat := ((34842643514746411000529514651190859535786272262184710373606694536008479410179895889281 : Rat) / 3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121)
def q11EdgeS000G033082F03LogP5 : Rat := ((84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601 : Rat) / 4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849)
def q11EdgeS000G033082F03LogP6 : Rat := ((205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321 : Rat) / 5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081)
theorem q11EdgeS000G033082F03LogH6_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 6 0 = q11EdgeS000G033082F03LogH6 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082F03LogH5_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 5 1 = q11EdgeS000G033082F03LogH5 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319746501817544792329569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH6)) = q11EdgeS000G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 5 0 q11EdgeS000G033082F03LogH6 q11EdgeS000G033082F03LogH5 q11EdgeS000G033082F03LogH6_exact hBridge32
theorem q11EdgeS000G033082F03LogH4_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 4 2 = q11EdgeS000G033082F03LogH4 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH4 = N3.frac (14539077567323396980345748) (130654903679936934440627331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14517211519992992715625259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (1 : Int) * (14517211519992992715625259 : Int) = (2429560814489362746721 : Int) * 1319746501817544792329569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH5) = N3.frac (2429560814489362746721) (14517211519992992715625259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14517211519992992715625259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130654903679936934440627331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14517211519992992715625259 + (2429560814489362746721 : Int) * 9) * (130654903679936934440627331 : Int) = (14539077567323396980345748 : Int) * 9 * 14517211519992992715625259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH5)) = N3.frac (14539077567323396980345748) (130654903679936934440627331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130654903679936934440627331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130654903679936934440627331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14539077567323396980345748 : Int) * 130654903679936934440627331 = (14539077567323396980345748 : Int) * 130654903679936934440627331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH5)) = q11EdgeS000G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 4 1 q11EdgeS000G033082F03LogH5 q11EdgeS000G033082F03LogH4 q11EdgeS000G033082F03LogH5_exact hBridge32
theorem q11EdgeS000G033082F03LogH3_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 3 3 = q11EdgeS000G033082F03LogH3 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH3 = N3.frac (24668373869837108715750262427496462604289713413785) (172431352076905029224538193923492274218573260850339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH4 = N3.frac (14539077567323396980345748) (130654903679936934440627331) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130654903679936934440627331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (14539077567323396980345748 : Int) * (172431352076905029224538193923492274218573260850339 : Int) = (35323573136390255101949009854709144493533292308 : Int) * 1319746501817544792329569 * 130654903679936934440627331 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH4) = N3.frac (35323573136390255101949009854709144493533292308) (172431352076905029224538193923492274218573260850339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172431352076905029224538193923492274218573260850339 + (35323573136390255101949009854709144493533292308 : Int) * 7) * (172431352076905029224538193923492274218573260850339 : Int) = (24668373869837108715750262427496462604289713413785 : Int) * 7 * 172431352076905029224538193923492274218573260850339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH4)) = N3.frac (24668373869837108715750262427496462604289713413785) (172431352076905029224538193923492274218573260850339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24668373869837108715750262427496462604289713413785 : Int) * 172431352076905029224538193923492274218573260850339 = (24668373869837108715750262427496462604289713413785 : Int) * 172431352076905029224538193923492274218573260850339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH4)) = q11EdgeS000G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 3 2 q11EdgeS000G033082F03LogH4 q11EdgeS000G033082F03LogH3 q11EdgeS000G033082F03LogH4_exact hBridge32
theorem q11EdgeS000G033082F03LogH2_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 2 4 = q11EdgeS000G033082F03LogH2 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH2 = N3.frac (227865340279721496948671786834441176018847528042541887706904140615798118816) (1137828368535824245766035715825754516121167767460985221572160559448366869455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH3 = N3.frac (24668373869837108715750262427496462604289713413785) (172431352076905029224538193923492274218573260850339) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172431352076905029224538193923492274218573260850339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227565673707164849153207143165150903224233553492197044314432111889673373891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (24668373869837108715750262427496462604289713413785 : Int) * (227565673707164849153207143165150903224233553492197044314432111889673373891 : Int) = (59933314511329559092928733858054558922794910068968678494405745224948985 : Int) * 1319746501817544792329569 * 172431352076905029224538193923492274218573260850339 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH3) = N3.frac (59933314511329559092928733858054558922794910068968678494405745224948985) (227565673707164849153207143165150903224233553492197044314432111889673373891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227565673707164849153207143165150903224233553492197044314432111889673373891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1137828368535824245766035715825754516121167767460985221572160559448366869455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227565673707164849153207143165150903224233553492197044314432111889673373891 + (59933314511329559092928733858054558922794910068968678494405745224948985 : Int) * 5) * (1137828368535824245766035715825754516121167767460985221572160559448366869455 : Int) = (227865340279721496948671786834441176018847528042541887706904140615798118816 : Int) * 5 * 227565673707164849153207143165150903224233553492197044314432111889673373891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH3)) = N3.frac (227865340279721496948671786834441176018847528042541887706904140615798118816) (1137828368535824245766035715825754516121167767460985221572160559448366869455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1137828368535824245766035715825754516121167767460985221572160559448366869455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1137828368535824245766035715825754516121167767460985221572160559448366869455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227865340279721496948671786834441176018847528042541887706904140615798118816 : Int) * 1137828368535824245766035715825754516121167767460985221572160559448366869455 = (227865340279721496948671786834441176018847528042541887706904140615798118816 : Int) * 1137828368535824245766035715825754516121167767460985221572160559448366869455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH3)) = q11EdgeS000G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 2 3 q11EdgeS000G033082F03LogH3 q11EdgeS000G033082F03LogH2 q11EdgeS000G033082F03LogH3_exact hBridge32
theorem q11EdgeS000G033082F03LogH1_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 1 5 = q11EdgeS000G033082F03LogH1 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH1 = N3.frac (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301) (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH2 = N3.frac (227865340279721496948671786834441176018847528042541887706904140615798118816) (1137828368535824245766035715825754516121167767460985221572160559448366869455) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1137828368535824245766035715825754516121167767460985221572160559448366869455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (227865340279721496948671786834441176018847528042541887706904140615798118816 : Int) * (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) = (553612701723895956621713372844031232801489619152610557314081988001435893257464660013422472402336 : Int) * 1319746501817544792329569 * 1137828368535824245766035715825754516121167767460985221572160559448366869455 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH2) = N3.frac (553612701723895956621713372844031232801489619152610557314081988001435893257464660013422472402336) (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 + (553612701723895956621713372844031232801489619152610557314081988001435893257464660013422472402336 : Int) * 3) * (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) = (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301 : Int) * 3 * 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH2)) = N3.frac (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301) (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301 : Int) * 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 = (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301 : Int) * 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH2)) = q11EdgeS000G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 1 4 q11EdgeS000G033082F03LogH2 q11EdgeS000G033082F03LogH1 q11EdgeS000G033082F03LogH2_exact hBridge32
theorem q11EdgeS000G033082F03LogH0_exact : hsum (q11EdgeS000G033082F03LogY ^ 2) 0 6 = q11EdgeS000G033082F03LogH0 := by
  have hBridge1 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt2 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge6 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge8 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F03LogH0 = N3.frac (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276) (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F03LogH1 = N3.frac (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301) (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895) := rfl
  have hInt19 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2429560814489362746721 : Int) * (501101949049696628877289191954645184282155976984131190408014511448608109953488843793386072192207301 : Int) * (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) = (1217457659475388094282368773357894410437306663351822105615186425726766068800117622785733593527123855975467176669190010021 : Int) * 1319746501817544792329569 * 1501645009043918198762002435745403459148063462094935739552101288381820022180694137400117949159414895 := rfl
  have hBridge23 : ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH1) = N3.frac (1217457659475388094282368773357894410437306663351822105615186425726766068800117622785733593527123855975467176669190010021) (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 + (1217457659475388094282368773357894410437306663351822105615186425726766068800117622785733593527123855975467176669190010021 : Int) * 1) * (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) = (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276 : Int) * 1 * 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH1)) = N3.frac (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276) (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276 : Int) * 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 = (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276 : Int) * 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F03LogY ^ 2) * q11EdgeS000G033082F03LogH1)) = q11EdgeS000G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 0 5 q11EdgeS000G033082F03LogH1 q11EdgeS000G033082F03LogH0 q11EdgeS000G033082F03LogH1_exact hBridge32
theorem q11EdgeS000G033082F03LogP0_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F03LogP0 := by
  have hBridge1 : q11EdgeS000G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082F03LogP1_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F03LogP1 := by
  have hBridge1 : q11EdgeS000G033082F03LogP1 = N3.frac (2429560814489362746721) (1319746501817544792329569) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2429560814489362746721 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP0 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2429560814489362746721 : Int) * 1319746501817544792329569 = (2429560814489362746721 : Int) * 1319746501817544792329569 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP0 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 0 q11EdgeS000G033082F03LogP0 q11EdgeS000G033082F03LogP1 q11EdgeS000G033082F03LogP0_exact hBridge19
theorem q11EdgeS000G033082F03LogP2_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F03LogP2 := by
  have hBridge1 : q11EdgeS000G033082F03LogP2 = N3.frac (5902765751302215702768973079666321596251841) (1741730829059646759843820140641336103217911725761) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP1 = N3.frac (2429560814489362746721) (1319746501817544792329569) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741730829059646759843820140641336103217911725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2429560814489362746721 : Int) * (2429560814489362746721 : Int) * (1741730829059646759843820140641336103217911725761 : Int) = (5902765751302215702768973079666321596251841 : Int) * 1319746501817544792329569 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP1 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (5902765751302215702768973079666321596251841) (1741730829059646759843820140641336103217911725761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741730829059646759843820140641336103217911725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741730829059646759843820140641336103217911725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5902765751302215702768973079666321596251841 : Int) * 1741730829059646759843820140641336103217911725761 = (5902765751302215702768973079666321596251841 : Int) * 1741730829059646759843820140641336103217911725761 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP1 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 1 q11EdgeS000G033082F03LogP1 q11EdgeS000G033082F03LogP2 q11EdgeS000G033082F03LogP1_exact hBridge19
theorem q11EdgeS000G033082F03LogP3_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F03LogP3 := by
  have hBridge1 : q11EdgeS000G033082F03LogP3 = N3.frac (14341128366473726404130867748258437137337419659458896090212963361) (2298643168759240900537445890557079830547813671638353982974061736259327009) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP2 = N3.frac (5902765751302215702768973079666321596251841) (1741730829059646759843820140641336103217911725761) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (1741730829059646759843820140641336103217911725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298643168759240900537445890557079830547813671638353982974061736259327009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5902765751302215702768973079666321596251841 : Int) * (2429560814489362746721 : Int) * (2298643168759240900537445890557079830547813671638353982974061736259327009 : Int) = (14341128366473726404130867748258437137337419659458896090212963361 : Int) * 1741730829059646759843820140641336103217911725761 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP2 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (14341128366473726404130867748258437137337419659458896090212963361) (2298643168759240900537445890557079830547813671638353982974061736259327009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298643168759240900537445890557079830547813671638353982974061736259327009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298643168759240900537445890557079830547813671638353982974061736259327009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14341128366473726404130867748258437137337419659458896090212963361 : Int) * 2298643168759240900537445890557079830547813671638353982974061736259327009 = (14341128366473726404130867748258437137337419659458896090212963361 : Int) * 2298643168759240900537445890557079830547813671638353982974061736259327009 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP2 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 2 q11EdgeS000G033082F03LogP2 q11EdgeS000G033082F03LogP3 q11EdgeS000G033082F03LogP2_exact hBridge19
theorem q11EdgeS000G033082F03LogP4_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F03LogP4 := by
  have hBridge1 : q11EdgeS000G033082F03LogP4 = N3.frac (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281) (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP3 = N3.frac (14341128366473726404130867748258437137337419659458896090212963361) (2298643168759240900537445890557079830547813671638353982974061736259327009) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (2298643168759240900537445890557079830547813671638353982974061736259327009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14341128366473726404130867748258437137337419659458896090212963361 : Int) * (2429560814489362746721 : Int) * (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 : Int) = (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281 : Int) * 2298643168759240900537445890557079830547813671638353982974061736259327009 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP3 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281) (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281 : Int) * 3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 = (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281 : Int) * 3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP3 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 3 q11EdgeS000G033082F03LogP3 q11EdgeS000G033082F03LogP4 q11EdgeS000G033082F03LogP3_exact hBridge19
theorem q11EdgeS000G033082F03LogP5_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F03LogP5 := by
  have hBridge1 : q11EdgeS000G033082F03LogP5 = N3.frac (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601) (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP4 = N3.frac (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281) (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34842643514746411000529514651190859535786272262184710373606694536008479410179895889281 : Int) * (2429560814489362746721 : Int) * (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 : Int) = (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601 : Int) * 3033626280896804441943439264132128200299118105242294423337578360367313176122614418990137271029121 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP4 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601) (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601 : Int) * 4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 = (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601 : Int) * 4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP4 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 4 q11EdgeS000G033082F03LogP4 q11EdgeS000G033082F03LogP5 q11EdgeS000G033082F03LogP4_exact hBridge19
theorem q11EdgeS000G033082F03LogP6_exact : (q11EdgeS000G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F03LogP6 := by
  have hBridge1 : q11EdgeS000G033082F03LogP6 = N3.frac (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321) (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081) := rfl
  have hBridge2 : q11EdgeS000G033082F03LogP5 = N3.frac (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601) (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849) := rfl
  have hBridge3 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hInt4 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge8 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge10 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge9.trans hBridge8
  have hInt11 : (4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84652321356649803047421983201968083838260329023380371542282369021432147688193639867109008095846367061797601 : Int) * (2429560814489362746721 : Int) * (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 : Int) = (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321 : Int) * 4003617672035326172157412349466595066114579417650906030389707541664956816174155583254298824761417645602731904163628378849 * 1319746501817544792329569 := rfl
  have hBridge15 : (q11EdgeS000G033082F03LogP5 * (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321) (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321 : Int) * 5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 = (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321 : Int) * 5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 := rfl
  have hBridge19 : (q11EdgeS000G033082F03LogP5 * (q11EdgeS000G033082F03LogY ^ 2)) = q11EdgeS000G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03LogY ^ 2) 5 q11EdgeS000G033082F03LogP5 q11EdgeS000G033082F03LogP6 q11EdgeS000G033082F03LogP5_exact hBridge19
def q11EdgeS000G033082F03LogPositive : QI := ⟨((1952513154011 : Rat) / 549755813888), ((488128288503 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082F03LogPositive_exact : logPos q11EdgeS000G033082F03LogArgument q11EdgeS000G033082F03LogK = q11EdgeS000G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082F03LogArgument q11EdgeS000G033082F03LogK q11EdgeS000G033082F03LogDown q11EdgeS000G033082F03LogUp q11EdgeS000G033082F03LogY q11EdgeS000G033082F03LogH0 q11EdgeS000G033082F03LogP6 q11EdgeS000G033082F03LogPositive
    q11EdgeS000G033082F03LogDown_exact q11EdgeS000G033082F03LogUp_exact q11EdgeS000G033082F03LogY_exact q11EdgeS000G033082F03LogH0_exact q11EdgeS000G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03LogDown = N3.frac (599046389199) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082F03LogUp = N3.frac (1198092778399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F03LogY = N3.frac (49290575311) (1148802203087) := rfl
  have hBridge7 : q11EdgeS000G033082F03LogH0 = N3.frac (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276) (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255) := rfl
  have hBridge8 : q11EdgeS000G033082F03LogP6 = N3.frac (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321) (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599046389199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599046389198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148802203087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148802203086 rfl
  have hInt15 : (0 : Int) * 1148802203087 ≤ (49290575311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49290575311 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G033082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49290575311 : Int) * (1983008205316961843312201481759322452137154118400550307148520419549880390075007131333663651850428858429327759737665237540276 : Int) * (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) = (97743615286506658363493448821863676103399587974236135778348327402044696088034195945864016101076848154058537112452301994285678573725836 : Int) * 1148802203087 * 1981790747657486455217919112985964557726716811737198485042905233124153624006207013710877918256901734573352292560996047530255 := rfl
  have hBridge21 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0) = N3.frac (97743615286506658363493448821863676103399587974236135778348327402044696088034195945864016101076848154058537112452301994285678573725836) (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (97743615286506658363493448821863676103399587974236135778348327402044696088034195945864016101076848154058537112452301994285678573725836 : Int) * (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) = (195487230573013316726986897643727352206799175948472271556696654804089392176068391891728032202153696308117074224904603988571357147451672 : Int) * 1 * 2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) = N3.frac (195487230573013316726986897643727352206799175948472271556696654804089392176068391891728032202153696308117074224904603988571357147451672) (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6069995607959198851758331452813525595651710687291661379537604951792388126421943880566043856973404769678046736831821476512504818559304561619922679659765532047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49290575311 : Int) * (205667962823677372300233150787458002089776233326020123437020601943847875276794914574980783404368243204908972005397670373128416321 : Int) * (6069995607959198851758331452813525595651710687291661379537604951792388126421943880566043856973404769678046736831821476512504818559304561619922679659765532047 : Int) = (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 1148802203087 * 5283760417283524042349581794046326336623224856407627220601823117847929053082756016396535482224267794796817114638226705715134405223705745596886081 := rfl
  have hBridge31 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) = N3.frac (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831) (6069995607959198851758331452813525595651710687291661379537604951792388126421943880566043856973404769678046736831821476512504818559304561619922679659765532047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148802203087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49290575311 : Int) * (49290575311 : Int) * (1319746501817544792329569 : Int) = (2429560814489362746721 : Int) * 1148802203087 * 1148802203087 := rfl
  have hBridge36 : (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) = N3.frac (2429560814489362746721) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G033082F03LogY ^ 2) = (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogY) := pow_two q11EdgeS000G033082F03LogY
  have hBridge38 : (q11EdgeS000G033082F03LogY ^ 2) = N3.frac (2429560814489362746721) (1319746501817544792329569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319746501817544792329569 - (2429560814489362746721 : Int) * 1) * (1319746501817544792329569 : Int) = (1317316941003055429582848 : Int) * 1 * 1319746501817544792329569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2)) = N3.frac (1317316941003055429582848) (1319746501817544792329569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6069995607959198851758331452813525595651710687291661379537604951792388126421943880566043856973404769678046736831821476512504818559304561619922679659765532047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319746501817544792329569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6058821171464834087838282416833533538384497371900760573231701663000595130989164180409335466437663830353123904845429362131117833176384384388877838655185485824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317316941003055429582848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 1319746501817544792329569 * (6058821171464834087838282416833533538384497371900760573231701663000595130989164180409335466437663830353123904845429362131117833176384384388877838655185485824 : Int) = (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 6069995607959198851758331452813525595651710687291661379537604951792388126421943880566043856973404769678046736831821476512504818559304561619922679659765532047 * (1317316941003055429582848 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))) = N3.frac (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831) (6058821171464834087838282416833533538384497371900760573231701663000595130989164180409335466437663830353123904845429362131117833176384384388877838655185485824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6058821171464834087838282416833533538384497371900760573231701663000595130989164180409335466437663830353123904845429362131117833176384384388877838655185485824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * (3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 : Int) = (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 1 * 6058821171464834087838282416833533538384497371900760573231701663000595130989164180409335466437663830353123904845429362131117833176384384388877838655185485824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2)))) = N3.frac (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831) (3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G033082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G033082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G033082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198092778399 : Int) * 549755813888 - (599046389199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198092778398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599046389199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198092778398 : Int) = (1 : Int) * 1099511627776 * (599046389199 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) / q11EdgeS000G033082F03LogDown) = N3.frac (1) (1198092778398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((195487230573013316726986897643727352206799175948472271556696654804089392176068391891728032202153696308117074224904603988571357147451672 : Int) * 3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 - (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185) * (18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240 : Int) = (1589621238170375722063598990785400950163868381908036445528597483850120271328742834594028262607927784661495246320094017809692426225116008597349338854551048143 : Int) * 2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 * 3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) = N3.frac (1589621238170375722063598990785400950163868381908036445528597483850120271328742834594028262607927784661495246320094017809692426225116008597349338854551048143) (18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1589621238170375722063598990785400950163868381908036445528597483850120271328742834594028262607927784661495246320094017809692426225116008597349338854551048143 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240) * (353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000 : Int) = (1254101070541222158000420539598879709546287881172554770664470575447571071278719926919895985939083543483254427884775939188017795706833746301321288110958512870689598185849683 : Int) * 18513064690586993046172529606991352478397075303030101751541310636946262900244668329028525036337306148301211931472145273178415601372285618966015618113066762240 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogK : Rat) * L2.lo)) = N3.frac (1254101070541222158000420539598879709546287881172554770664470575447571071278719926919895985939083543483254427884775939188017795706833746301321288110958512870689598185849683) (353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((195487230573013316726986897643727352206799175948472271556696654804089392176068391891728032202153696308117074224904603988571357147451672 : Int) * 3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 + (10137492210620417733331227421748017606255710811894102910173980145571786689458194707559901860770791858068329689531644570030639675344412050831 : Int) * 2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185) * (166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160 : Int) = (14306591143533382613696534085314559217909831829454264697885566663002402561096501524242790203872767893542661901667950547803497684506946780746508337576285024697 : Int) * 2276685576966353324243207643678040954826151861803054239286688349531989011050565668313647767750429011520738829697054420729856309286897185 * 3029410585732417043919141208416766769192248685950380286615850831500297565494582090204667733218831915176561952422714681065558916588192192194438919327592742912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) = N3.frac (14306591143533382613696534085314559217909831829454264697885566663002402561096501524242790203872767893542661901667950547803497684506946780746508337576285024697) (166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198092778398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14306591143533382613696534085314559217909831829454264697885566663002402561096501524242790203872767893542661901667950547803497684506946780746508337576285024697 : Int) * 1198092778398 + (1 : Int) * 166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160) * (55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720 : Int) = (4768863714557483876133370933540434516333129280297860371826026835166847596593691842994321769991165597144509207966715038301580294003966354111551298260015419539 : Int) * 166617582215282937415552766462922172305573677727270915763871795732516366102202014961256725327035755334710907383249307458605740412350570570694140563017600860160 * 1198092778398 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) / q11EdgeS000G033082F03LogDown)) = N3.frac (4768863714557483876133370933540434516333129280297860371826026835166847596593691842994321769991165597144509207966715038301580294003966354111551298260015419539) (55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4768863714557483876133370933540434516333129280297860371826026835166847596593691842994321769991165597144509207966715038301580294003966354111551298260015419539 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720) * (1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000 : Int) = (3762303211624550658079864789793172266180331540526152420102241043686652772034718263859938791818239633976364147007131859943375843371659009202295687981651527370050862319384071 : Int) * 55539194071760979138517588820974057435191225909090305254623931910838788700734004987085575109011918444903635794416435819535246804116856856898046854339200286720 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) / q11EdgeS000G033082F03LogDown)) + ((q11EdgeS000G033082F03LogK : Rat) * L2.hi)) = N3.frac (3762303211624550658079864789793172266180331540526152420102241043686652772034718263859938791818239633976364147007131859943375843371659009202295687981651527370050862319384071) (1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905026308022 : Int) * 353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000 ≤ (1254101070541222158000420539598879709546287881172554770664470575447571071278719926919895985939083543483254427884775939188017795706833746301321288110958512870689598185849683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320322069244210900366598576688744203635368523427482117348239099348819333939311393052715492933660189491203539952691074723408579731671855982235585133901100954961524983595008 rfl
  have hInt114 : (1254101070541222158000420539598879709546287881172554770664470575447571071278719926919895985939083543483254427884775939188017795706833746301321288110958512870689598185849683 : Int) * 1099511627776 < ((3905026308022 : Int)+1) * 353108686267604695247126190318896340911809450207330737143350804079938180928128592091150761343713877645515669469302087272232353236623489741630852091084800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32786617023393794880527613630152137276440926779848619795111704731118846988817199038435268410053688154312129516611012548823773504951633759395266957183699045038475016404991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogK : Rat) * L2.lo))) = N3.frac (3905026308022) 1099511627776 := root129_rdn_cert (3905026308022 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905026308024 : Int)-1) * 1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000 < (3762303211624550658079864789793172266180331540526152420102241043686652772034718263859938791818239633976364147007131859943375843371659009202295687981651527370050862319384071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873810824448413890111839270053405728420957855138041811200517369261967429323729889213680256178958716825581221891888879054555384794673656170073308401188740698442702935556095 rfl
  have hInt118 : (3762303211624550658079864789793172266180331540526152420102241043686652772034718263859938791818239633976364147007131859943375843371659009202295687981651527370050862319384071 : Int) * 1099511627776 ≤ (3905026308024 : Int) * 1059326058802814085741378570956689022735428350621992211430052412239814542784385776273452284031141632936547008407906261816697059709870469224892556273254400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185515234354400195629539300903283294314470495483950400229535042977847113460655887059772027852182916110965786516017382762141674915196813054819247872065659301557297064443904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) / q11EdgeS000G033082F03LogDown)) + ((q11EdgeS000G033082F03LogK : Rat) * L2.hi))) = N3.frac (3905026308024) 1099511627776 := root129_rup_cert (3905026308024 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G033082F03LogPositive.lo = N3.frac (1952513154011) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G033082F03LogPositive.hi = N3.frac (488128288503) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905026308022 : Int) * 549755813888 = (1952513154011 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogK : Rat) * L2.lo))) = q11EdgeS000G033082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905026308024 : Int) * 137438953472 = (488128288503 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082F03LogY * q11EdgeS000G033082F03LogP6) / ((1 : Rat) - (q11EdgeS000G033082F03LogY ^ 2))))) + ((q11EdgeS000G033082F03LogUp - q11EdgeS000G033082F03LogDown) / q11EdgeS000G033082F03LogDown)) + ((q11EdgeS000G033082F03LogK : Rat) * L2.hi))) = q11EdgeS000G033082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G033082F03LogValue : QI := ⟨((1952513154011 : Rat) / 549755813888), ((488128288503 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082F03LogValue_exact : logI q11EdgeS000G033082F03LogArgument = q11EdgeS000G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082F03LogArgument q11EdgeS000G033082F03LogK q11EdgeS000G033082F03LogPositive q11EdgeS000G033082F03LogValue q11EdgeS000G033082F03LogK_exact q11EdgeS000G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03LogArgument = N3.frac (54554945436514560436777371209756858327467321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (54554945436514560436777371209756858327467321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54554945436514560436777371209756858327467320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F03LogPositive.lo = N3.frac (1952513154011) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082F03LogPositive.hi = N3.frac (488128288503) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G033082F03LogValue.lo = N3.frac (1952513154011) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082F03LogValue.hi = N3.frac (488128288503) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952513154011 : Int) * 549755813888 = (1952513154011 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082F03LogPositive.lo = q11EdgeS000G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (488128288503 : Int) * 137438953472 = (488128288503 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G033082F03LogPositive.hi = q11EdgeS000G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082F03AtanMagnitude : Rat := ((7385765601025323483861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082F03AtanReduced : Rat := ((73565774825000000000 : Rat) / 7385765601025323483861)
def q11EdgeS000G033082F03AtanRatio : Rat := ((73565774825000000000 : Rat) / 7385765601025323483861)
def q11EdgeS000G033082F03AtanDown : Rat := ((5475832107 : Rat) / 549755813888)
def q11EdgeS000G033082F03AtanUp : Rat := ((10951664215 : Rat) / 1099511627776)
def q11EdgeS000G033082F03AtanIndex : Nat := 0
theorem q11EdgeS000G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082F03AtanArgument = q11EdgeS000G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082F03AtanArgument = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (7385765601025323483861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385765601025323483861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082F03AtanMagnitude = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7385765601025323483861 : Int) * 73565774825000000000 = (7385765601025323483861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082F03AtanArgument = q11EdgeS000G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082F03AtanMagnitude = q11EdgeS000G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G033082F03AtanMagnitude = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (7385765601025323483861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7312199826200323483860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (7385765601025323483861 : Int) = (73565774825000000000 : Int) * 1 * (7385765601025323483861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082F03AtanMagnitude) = N3.frac (73565774825000000000) (7385765601025323483861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082F03AtanReduced = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hInt14 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 7385765601025323483861 = (73565774825000000000 : Int) * 7385765601025323483861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082F03AtanMagnitude) = q11EdgeS000G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082F03AtanIndex_exact : atIdx q11EdgeS000G033082F03AtanReduced = q11EdgeS000G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G033082F03AtanReduced = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7385765601025323483861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7385765601025323483860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 7385765601025323483861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6797239402425323483860 rfl
  have hBridge13 : q11EdgeS000G033082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082F03AtanIndex]
theorem q11EdgeS000G033082F03AtanRatio_exact : (q11EdgeS000G033082F03AtanReduced - (q11EdgeS000G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082F03AtanReduced * ((q11EdgeS000G033082F03AtanIndex : Rat) / 4)) = q11EdgeS000G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G033082F03AtanReduced = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 7385765601025323483861) * (7385765601025323483861 : Int) = (73565774825000000000 : Int) * 7385765601025323483861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082F03AtanReduced - ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (7385765601025323483861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7385765601025323483861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082F03AtanReduced * ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082F03AtanReduced * ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (7385765601025323483861 : Int) = (73565774825000000000 : Int) * 7385765601025323483861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F03AtanReduced - ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F03AtanReduced * ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (7385765601025323483861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082F03AtanRatio = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hInt35 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7385765601025323483861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 7385765601025323483861 = (73565774825000000000 : Int) * 7385765601025323483861 := rfl
  have hBridge38 : ((q11EdgeS000G033082F03AtanReduced - ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F03AtanReduced * ((q11EdgeS000G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082F03AtanDown_exact : rdn q11EdgeS000G033082F03AtanRatio = q11EdgeS000G033082F03AtanDown := by
  have hBridge1 : q11EdgeS000G033082F03AtanRatio = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hInt2 : 0 < (7385765601025323483861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10951664214 : Int) * 7385765601025323483861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697194633225679749746 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((10951664214 : Int)+1) * 7385765601025323483861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6688570967799643734114 rfl
  have hBridge5 : (rdn q11EdgeS000G033082F03AtanRatio) = N3.frac (10951664214) 1099511627776 := root129_rdn_cert (10951664214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10951664214 : Int) * 549755813888 = (5475832107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082F03AtanRatio) = q11EdgeS000G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082F03AtanUp_exact : rup q11EdgeS000G033082F03AtanRatio = q11EdgeS000G033082F03AtanUp := by
  have hBridge1 : q11EdgeS000G033082F03AtanRatio = N3.frac (73565774825000000000) (7385765601025323483861) := rfl
  have hInt2 : 0 < (7385765601025323483861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10951664215 : Int)-1) * 7385765601025323483861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697194633225679749745 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (10951664215 : Int) * 7385765601025323483861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6688570967799643734115 rfl
  have hBridge5 : (rup q11EdgeS000G033082F03AtanRatio) = N3.frac (10951664215) 1099511627776 := root129_rup_cert (10951664215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F03AtanUp = N3.frac (10951664215) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10951664215 : Int) * 1099511627776 = (10951664215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082F03AtanRatio) = q11EdgeS000G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082F03AtanH0 : Rat := ((970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G033082F03AtanH1 : Rat := ((3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G033082F03AtanH2 : Rat := ((2125587245756915066436487841050731155798199602884675372853554003583837093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G033082F03AtanH3 : Rat := ((1004704848684236725168684352145766569254287736535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G033082F03AtanH4 : Rat := ((3324276141304853761906943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F03AtanP1 : Rat := ((29984737264052059449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082F03AtanP2 : Rat := ((899084468794232183496749925258230183601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082F03AtanP3 : Rat := ((26958811574984864742812968728630577103310201053737436895849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082F03AtanP4 : Rat := ((808352882027006664966112333861686338821517301655883335705748787572606169327201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082F03AtanP5 : Rat := ((24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082F03AtanP6 : Rat := ((726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082F03AtanH6_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 6 0 = q11EdgeS000G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082F03AtanH5_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 5 1 = q11EdgeS000G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-29984737264052059449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH6)) = q11EdgeS000G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 5 0 q11EdgeS000G033082F03AtanH6 q11EdgeS000G033082F03AtanH5 q11EdgeS000G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdd831ee51fc54a5 : q11EdgeS000G033082F03AtanH4 = N3.frac (3324276141304853761906943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanH4_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 4 2 = q11EdgeS000G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH4 = N3.frac (3324276141304853761906943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fdd831ee51fc54a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29984737264052059449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-29984737264052059449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH5) = N3.frac (-29984737264052059449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-29984737264052059449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324276141304853761906943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH5)) = N3.frac (3324276141304853761906943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324276141304853761906943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324276141304853761906943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH5)) = q11EdgeS000G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 4 1 q11EdgeS000G033082F03AtanH5 q11EdgeS000G033082F03AtanH4 q11EdgeS000G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c53b7e25dfb7ffb : q11EdgeS000G033082F03AtanH3 = N3.frac (1004704848684236725168684352145766569254287736535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanH3_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 3 3 = q11EdgeS000G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH3 = N3.frac (1004704848684236725168684352145766569254287736535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c53b7e25dfb7ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH4 = N3.frac (3324276141304853761906943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fdd831ee51fc54a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29984737264052059449 : Int) * (3324276141304853761906943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-11075282965575870906995763811143822737983823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH4) = N3.frac (-11075282965575870906995763811143822737983823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-11075282965575870906995763811143822737983823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004704848684236725168684352145766569254287736535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH4)) = N3.frac (1004704848684236725168684352145766569254287736535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004704848684236725168684352145766569254287736535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004704848684236725168684352145766569254287736535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH4)) = q11EdgeS000G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 3 2 q11EdgeS000G033082F03AtanH4 q11EdgeS000G033082F03AtanH3 q11EdgeS000G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bfec0f16a1b540e : q11EdgeS000G033082F03AtanH2 = N3.frac (2125587245756915066436487841050731155798199602884675372853554003583837093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanH2_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 2 4 = q11EdgeS000G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH2 = N3.frac (2125587245756915066436487841050731155798199602884675372853554003583837093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bfec0f16a1b540e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH3 = N3.frac (1004704848684236725168684352145766569254287736535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c53b7e25dfb7ffb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-29984737264052059449 : Int) * (1004704848684236725168684352145766569254287736535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-30125810915716018683392906118536711348392108760737227300691469269215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH3) = N3.frac (-30125810915716018683392906118536711348392108760737227300691469269215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-30125810915716018683392906118536711348392108760737227300691469269215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125587245756915066436487841050731155798199602884675372853554003583837093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH3)) = N3.frac (2125587245756915066436487841050731155798199602884675372853554003583837093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125587245756915066436487841050731155798199602884675372853554003583837093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125587245756915066436487841050731155798199602884675372853554003583837093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH3)) = q11EdgeS000G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 2 3 q11EdgeS000G033082F03AtanH3 q11EdgeS000G033082F03AtanH2 q11EdgeS000G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86c234810d8eb0b3 : q11EdgeS000G033082F03AtanH1 = N3.frac (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanH1_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 1 5 = q11EdgeS000G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH1 = N3.frac (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86c234810d8eb0b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH2 = N3.frac (2125587245756915066436487841050731155798199602884675372853554003583837093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bfec0f16a1b540e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-29984737264052059449 : Int) * (2125587245756915066436487841050731155798199602884675372853554003583837093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-63735175095841153979076725243135249352208365941744114973463249756551295209700852136367341757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH2) = N3.frac (-63735175095841153979076725243135249352208365941744114973463249756551295209700852136367341757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-63735175095841153979076725243135249352208365941744114973463249756551295209700852136367341757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH2)) = N3.frac (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH2)) = q11EdgeS000G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 1 4 q11EdgeS000G033082F03AtanH2 q11EdgeS000G033082F03AtanH1 q11EdgeS000G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7c9d9e5777f12b1 : q11EdgeS000G033082F03AtanH0 = N3.frac (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanH0_exact : hsum (-q11EdgeS000G033082F03AtanDown ^ 2) 0 6 = q11EdgeS000G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge8 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (-29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F03AtanH0 = N3.frac (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7c9d9e5777f12b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F03AtanH1 = N3.frac (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86c234810d8eb0b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-29984737264052059449 : Int) * (3212133047715143655139950882618323579103666972977609597458247653264615480589162349626561224031689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-32104988497639126629988930484272589590798582802173218783681023445988285075595874637503229601897847202748917095959787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH1) = N3.frac (-32104988497639126629988930484272589590798582802173218783681023445988285075595874637503229601897847202748917095959787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-32104988497639126629988930484272589590798582802173218783681023445988285075595874637503229601897847202748917095959787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH1)) = N3.frac (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F03AtanDown ^ 2)) * q11EdgeS000G033082F03AtanH1)) = q11EdgeS000G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F03AtanDown ^ 2) 0 5 q11EdgeS000G033082F03AtanH1 q11EdgeS000G033082F03AtanH0 q11EdgeS000G033082F03AtanH1_exact hBridge33
theorem q11EdgeS000G033082F03AtanP0_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d12bff440694bf76 : q11EdgeS000G033082F03AtanP1 = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP1_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP1 = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d12bff440694bf76
  have hBridge2 : q11EdgeS000G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP0 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29984737264052059449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (29984737264052059449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP0 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 0 q11EdgeS000G033082F03AtanP0 q11EdgeS000G033082F03AtanP1 q11EdgeS000G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dec311ee6e8a4600 : q11EdgeS000G033082F03AtanP2 = N3.frac (899084468794232183496749925258230183601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP2_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP2 = N3.frac (899084468794232183496749925258230183601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dec311ee6e8a4600
  have hBridge2 : q11EdgeS000G033082F03AtanP1 = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d12bff440694bf76
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29984737264052059449 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (899084468794232183496749925258230183601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP1 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (899084468794232183496749925258230183601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (899084468794232183496749925258230183601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (899084468794232183496749925258230183601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP1 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 1 q11EdgeS000G033082F03AtanP1 q11EdgeS000G033082F03AtanP2 q11EdgeS000G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_035dd12b21bbbc85 : q11EdgeS000G033082F03AtanP3 = N3.frac (26958811574984864742812968728630577103310201053737436895849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP3_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP3 = N3.frac (26958811574984864742812968728630577103310201053737436895849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_035dd12b21bbbc85
  have hBridge2 : q11EdgeS000G033082F03AtanP2 = N3.frac (899084468794232183496749925258230183601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dec311ee6e8a4600
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (899084468794232183496749925258230183601 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26958811574984864742812968728630577103310201053737436895849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP2 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (26958811574984864742812968728630577103310201053737436895849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26958811574984864742812968728630577103310201053737436895849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26958811574984864742812968728630577103310201053737436895849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP2 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 2 q11EdgeS000G033082F03AtanP2 q11EdgeS000G033082F03AtanP3 q11EdgeS000G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c879ac17d0256b4 : q11EdgeS000G033082F03AtanP4 = N3.frac (808352882027006664966112333861686338821517301655883335705748787572606169327201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP4_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP4 = N3.frac (808352882027006664966112333861686338821517301655883335705748787572606169327201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c879ac17d0256b4
  have hBridge2 : q11EdgeS000G033082F03AtanP3 = N3.frac (26958811574984864742812968728630577103310201053737436895849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_035dd12b21bbbc85
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26958811574984864742812968728630577103310201053737436895849 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (808352882027006664966112333861686338821517301655883335705748787572606169327201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP3 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (808352882027006664966112333861686338821517301655883335705748787572606169327201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (808352882027006664966112333861686338821517301655883335705748787572606169327201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (808352882027006664966112333861686338821517301655883335705748787572606169327201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP3 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 3 q11EdgeS000G033082F03AtanP3 q11EdgeS000G033082F03AtanP4 q11EdgeS000G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70998d4e6e916e1d : q11EdgeS000G033082F03AtanP5 = N3.frac (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP5_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP5 = N3.frac (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_70998d4e6e916e1d
  have hBridge2 : q11EdgeS000G033082F03AtanP4 = N3.frac (808352882027006664966112333861686338821517301655883335705748787572606169327201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c879ac17d0256b4
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (808352882027006664966112333861686338821517301655883335705748787572606169327201 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP4 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP4 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 4 q11EdgeS000G033082F03AtanP4 q11EdgeS000G033082F03AtanP5 q11EdgeS000G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9524541b38181f9 : q11EdgeS000G033082F03AtanP6 = N3.frac (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanP6_exact : (q11EdgeS000G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G033082F03AtanP6 = N3.frac (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9524541b38181f9
  have hBridge2 : q11EdgeS000G033082F03AtanP5 = N3.frac (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_70998d4e6e916e1d
  have hBridge3 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5475832107 : Int) * (5475832107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29984737264052059449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F03AtanDown ^ 2) = (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanDown) := pow_two q11EdgeS000G033082F03AtanDown
  have hBridge10 : (q11EdgeS000G033082F03AtanDown ^ 2) = N3.frac (29984737264052059449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24238248784219065007021639764449978797314223112991769461040959483816267619035065558187238784772249 : Int) * (29984737264052059449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F03AtanP5 * (q11EdgeS000G033082F03AtanDown ^ 2)) = N3.frac (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F03AtanP5 * (q11EdgeS000G033082F03AtanDown ^ 2)) = q11EdgeS000G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F03AtanDown ^ 2) 5 q11EdgeS000G033082F03AtanP5 q11EdgeS000G033082F03AtanP6 q11EdgeS000G033082F03AtanP5_exact hBridge19
def q11EdgeS000G033082F03AtanSeries : QI := ⟨((20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Rat) / (5005 * 2 ^ 507)), ((20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G033082F03AtanShifted : QI := ⟨((20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Rat) / (5005 * 2 ^ 507)), ((20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G033082F03AtanPositive : QI := ⟨((62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G033082F03AtanValue : QI := ⟨((858078762059 : Rat) / 549755813888), ((214519690515 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5d8a7dc6f91b9b61 : q11EdgeS000G033082F03AtanSeries.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4226962b2de9fba : q11EdgeS000G033082F03AtanSeries.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanSeries_exact : atser q11EdgeS000G033082F03AtanRatio = q11EdgeS000G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082F03AtanRatio q11EdgeS000G033082F03AtanDown q11EdgeS000G033082F03AtanUp q11EdgeS000G033082F03AtanH0 q11EdgeS000G033082F03AtanP6 q11EdgeS000G033082F03AtanSeries
    q11EdgeS000G033082F03AtanDown_exact q11EdgeS000G033082F03AtanUp_exact q11EdgeS000G033082F03AtanH0_exact q11EdgeS000G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03AtanDown = N3.frac (5475832107) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082F03AtanUp = N3.frac (10951664215) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F03AtanH0 = N3.frac (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7c9d9e5777f12b1
  have hBridge7 : q11EdgeS000G033082F03AtanP6 = N3.frac (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9524541b38181f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5475832107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5475832107 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5475832107 : Int) * (970833327690662328663925559137054371567573977041466432679462268457168596164615673590610017290762423542272564764063986453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (5316120306314180943393309989380609541234429503581342762428953529112817153190319562762894306396582033341908781880298456821750446471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) = N3.frac (5316120306314180943393309989380609541234429503581342762428953529112817153190319562762894306396582033341908781880298456821750446471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5475832107 : Int) * (726777521535537923531711547919048189405051444577584253418897470324376663923036085274743366503664635433353408873430801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) = N3.frac (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat)) = N3.frac (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((5316120306314180943393309989380609541234429503581342762428953529112817153190319562762894306396582033341908781880298456821750446471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) - ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat))) = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((5316120306314180943393309989380609541234429503581342762428953529112817153190319562762894306396582033341908781880298456821750446471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3979711687070182503191056926757793112424397928204666907368823288543301441071309572667029642486035143866406454987031079358527707 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20887084070062745290647381687053017504964583733325543482364204282765917830452869295845544888018620128260803004762486262270952269850104059818980314816758107 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) + ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat))) = N3.frac (20887084070062745290647381687053017504964583733325543482364204282765917830452869295845544888018620128260803004762486262270952269850104059818980314816758107) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10951664215 : Int) * 549755813888 - (5475832107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082F03AtanUp - q11EdgeS000G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((20887084070062745290647381687053017504964583733325543482364204282765917830452869295845544888018620128260803004762486262270952269850104059818980314816758107 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) + ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F03AtanUp - q11EdgeS000G033082F03AtanDown)) = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082F03AtanSeries.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d8a7dc6f91b9b61
  have hBridge52 : q11EdgeS000G033082F03AtanSeries.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4226962b2de9fba
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) - ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat))) = q11EdgeS000G033082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanH0) + ((q11EdgeS000G033082F03AtanDown * q11EdgeS000G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F03AtanUp - q11EdgeS000G033082F03AtanDown)) = q11EdgeS000G033082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99b45811b6f17284 : q11EdgeS000G033082F03AtanShifted.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6eb1132c9f2cb363 : q11EdgeS000G033082F03AtanShifted.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanShifted_exact : atanS q11EdgeS000G033082F03AtanReduced = q11EdgeS000G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082F03AtanReduced q11EdgeS000G033082F03AtanRatio q11EdgeS000G033082F03AtanIndex q11EdgeS000G033082F03AtanSeries q11EdgeS000G033082F03AtanShifted
    q11EdgeS000G033082F03AtanIndex_exact q11EdgeS000G033082F03AtanRatio_exact q11EdgeS000G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03AtanSeries.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d8a7dc6f91b9b61
  have hBridge5 : q11EdgeS000G033082F03AtanSeries.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4226962b2de9fba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082F03AtanSeries.lo) = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082F03AtanSeries.hi) = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082F03AtanShifted.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b45811b6f17284
  have hBridge17 : q11EdgeS000G033082F03AtanShifted.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6eb1132c9f2cb363
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082F03AtanSeries.lo) = q11EdgeS000G033082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082F03AtanSeries.hi) = q11EdgeS000G033082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a454189c52c4b903 : q11EdgeS000G033082F03AtanPositive.lo = N3.frac (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bd2f2ccc39812a9 : q11EdgeS000G033082F03AtanPositive.hi = N3.frac (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F03AtanPositive_exact : atanP q11EdgeS000G033082F03AtanMagnitude = q11EdgeS000G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082F03AtanMagnitude q11EdgeS000G033082F03AtanReduced q11EdgeS000G033082F03AtanShifted q11EdgeS000G033082F03AtanPositive
    q11EdgeS000G033082F03AtanReduced_exact q11EdgeS000G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03AtanMagnitude = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (7385765601025323483861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7312199826200323483860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082F03AtanShifted.lo = N3.frac (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b45811b6f17284
  have hBridge24 : q11EdgeS000G033082F03AtanShifted.hi = N3.frac (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6eb1132c9f2cb363
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (20887084071970014760170274889941798527317464270468089100532927501766171807860704446332962725994954606511874454427395172215122209741671090858389234245222747 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F03AtanShifted.hi) = N3.frac (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (20887084070062745290647378622675018460924056276211709878863507715979513112859350621851612709676510503352432051149661548023891492717133719805049208750423717 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F03AtanShifted.lo) = N3.frac (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082F03AtanPositive.lo = N3.frac (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a454189c52c4b903
  have hBridge46 : q11EdgeS000G033082F03AtanPositive.hi = N3.frac (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd2f2ccc39812a9
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F03AtanShifted.hi) = q11EdgeS000G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F03AtanShifted.lo) = q11EdgeS000G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082F03AtanValue_exact : atanI q11EdgeS000G033082F03AtanArgument = q11EdgeS000G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082F03AtanArgument q11EdgeS000G033082F03AtanMagnitude q11EdgeS000G033082F03AtanPositive q11EdgeS000G033082F03AtanValue
    q11EdgeS000G033082F03AtanMagnitude_exact q11EdgeS000G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03AtanArgument = N3.frac (7385765601025323483861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (7385765601025323483861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385765601025323483861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F03AtanPositive.lo = N3.frac (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a454189c52c4b903
  have hBridge10 : q11EdgeS000G033082F03AtanPositive.hi = N3.frac (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd2f2ccc39812a9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716157524118 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3190041791562328942576409124216119264019974220672182121267541445848650610492199916898936639141233505870210327052065511581795030874531225527907139303091749133473697234944 rfl
  have hInt13 : (62430855763290629784316735521228014285032096064670675473089355957508202470325198227187302798211630118569987545410591558446157870612212376707643561944792268076283555045969 : Int) * 1099511627776 < ((1716157524118 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36808298033926416319669719861677761978275664061665560240460664846439312404657693020578521398190676422206420176020293266253000791909053716444527627749708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G033082F03AtanPositive.lo) = N3.frac (1716157524118) 1099511627776 := root129_rdn_cert (1716157524118 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716157524120 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3190042011455591856544594026593168037607065448733661719750322582678932877160747724237774141689463536648348383411340986933340020528579214627083660480263023354471207927807 rfl
  have hInt17 : (62430855763327008062667722403675823536901672656756219006911411155942494382950973235098353323742672172505258487393167353054788068969259224823756552165102081023145240599983 : Int) * 1099511627776 ≤ (1716157524120 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36808297814033153405701534959300713204688572833604080641977883709609030137989145213239683895642446391428282119661017790901455802255005727345351106572536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G033082F03AtanPositive.hi) = N3.frac (1716157524120) 1099511627776 := root129_rup_cert (1716157524120 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082F03AtanValue.lo = N3.frac (858078762059) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G033082F03AtanValue.hi = N3.frac (214519690515) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716157524118 : Int) * 549755813888 = (858078762059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082F03AtanPositive.lo) = q11EdgeS000G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716157524120 : Int) * 137438953472 = (214519690515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082F03AtanPositive.hi) = q11EdgeS000G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082F03 : EV := ⟨⟨((5137662499589 : Rat) / 1099511627776), ((1284415624899 : Rat) / 274877906944)⟩, ⟨((1952513154011 : Rat) / 1099511627776), ((488128288503 : Rat) / 274877906944)⟩, ⟨((858078762059 : Rat) / 549755813888), ((214519690515 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G033082F03AtU_exact : edge q11EdgeS000G033082F03U q11EdgeS000G033082Y = q11EdgeS000G033082F03 := by
  refine q11Edge082_exact q11EdgeS000G033082F03U q11EdgeS000G033082Y q11EdgeS000G033082F03LogArgument q11EdgeS000G033082F03AtanArgument q11EdgeS000G033082F03LogValue q11EdgeS000G033082F03AtanValue q11EdgeS000G033082F03
    q11EdgeS000G033082F03LogArgument_exact q11EdgeS000G033082F03AtanArgument_exact q11EdgeS000G033082F03LogValue_exact q11EdgeS000G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F03U = N3.frac (7385765601025323483861) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (7385765601025323483861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7385765601025323483861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082F03LogValue.lo = N3.frac (1952513154011) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082F03LogValue.hi = N3.frac (488128288503) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952513154011 : Int) * (1099511627776 : Int) = (1952513154011 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) = N3.frac (1952513154011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (488128288503 : Int) * (274877906944 : Int) = (488128288503 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) = N3.frac (488128288503) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082F03AtanValue.lo = N3.frac (858078762059) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G033082F03AtanValue.hi = N3.frac (214519690515) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952513154011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853001526235 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (853001526235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7385765601025323483861 : Int) * (853001526235 : Int) * (275059458707396763886618148864000 : Int) = (1260013866017712602523604078118667 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (1260013866017712602523604078118667) (275059458707396763886618148864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (858078762059 : Int) * (2148902021151537217864204288 : Int) = (197266340599209835514609375 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.lo) = N3.frac (197266340599209835514609375) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1260013866017712602523604078118667 : Int) * 2148902021151537217864204288 + (197266340599209835514609375 : Int) * 275059458707396763886618148864000) * (275059458707396763886618148864000 : Int) = (1285263957614411461469474078118667 : Int) * 275059458707396763886618148864000 * 2148902021151537217864204288 := rfl
  have hBridge57 : ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.lo)) = N3.frac (1285263957614411461469474078118667) (275059458707396763886618148864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((488128288503 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213250381559 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (213250381559) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7385765601025323483861 : Int) * (213250381559 : Int) * (343824323384245954858272686080000 : Int) = (1575017332523987194554761428519299 : Int) * 1250825601834534445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (1575017332523987194554761428519299) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (214519690515 : Int) * (537225505287884304466051072 : Int) = (49316585149859932140234375 : Int) * 250165120366906889 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.hi) = N3.frac (49316585149859932140234375) (537225505287884304466051072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537225505287884304466051072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343824323384245954858272686080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1575017332523987194554761428519299 : Int) * 537225505287884304466051072 + (49316585149859932140234375 : Int) * 343824323384245954858272686080000) * (343824323384245954858272686080000 : Int) = (1606579947019897551124511428519299 : Int) * 343824323384245954858272686080000 * 537225505287884304466051072 := rfl
  have hBridge77 : ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.hi)) = N3.frac (1606579947019897551124511428519299) (343824323384245954858272686080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275059458707396763886618148864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5137662499589 : Int) * 275059458707396763886618148864000 ≤ (1285263957614411461469474078118667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204026843640303286302196044398592 rfl
  have hInt80 : (1285263957614411461469474078118667 : Int) * 1099511627776 < ((5137662499589 : Int)+1) * 275059458707396763886618148864000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71032615067093477584422104465407 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.lo))) = N3.frac (5137662499589) 1099511627776 := root129_rdn_cert (5137662499589 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343824323384245954858272686080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5137662499596 : Int)-1) * 343824323384245954858272686080000 < (1606579947019897551124511428519299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262714616246957694081950782849023 rfl
  have hInt84 : (1606579947019897551124511428519299 : Int) * 1099511627776 ≤ (5137662499596 : Int) * 343824323384245954858272686080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81109707137288260776321903230976 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.hi))) = N3.frac (5137662499596) 1099511627776 := root129_rup_cert (5137662499596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082F03.g.lo = N3.frac (5137662499589) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5137662499589 : Int) * 1099511627776 = (5137662499589 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.lo))) = q11EdgeS000G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082F03.g.hi = N3.frac (1284415624899) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5137662499596 : Int) * 274877906944 = (1284415624899 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F03AtanValue.hi))) = q11EdgeS000G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082F03.l.lo = N3.frac (1952513154011) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952513154011 : Int) * 1099511627776 = (1952513154011 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.lo) = q11EdgeS000G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082F03.l.hi = N3.frac (488128288503) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (488128288503 : Int) * 274877906944 = (488128288503 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F03LogValue.hi) = q11EdgeS000G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082F03.a.lo = N3.frac (858078762059) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858078762059 : Int) * 549755813888 = (858078762059 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G033082F03AtanValue.lo = q11EdgeS000G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082F03.a.hi = N3.frac (214519690515) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214519690515 : Int) * 137438953472 = (214519690515 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G033082F03AtanValue.hi = q11EdgeS000G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082F03_exact : edge (q11EdgeS000G033082X + frequencyEdge 3) q11EdgeS000G033082Y = q11EdgeS000G033082F03 := by
  rw [q11EdgeS000G033082F03U_exact]
  exact q11EdgeS000G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
