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
def q11EdgeS000G033082F01U : Rat := ((4884114397356254593861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082F01LogArgument : Rat := ((23859985369688252594655338169281066058887321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082F01AtanArgument : Rat := ((4884114397356254593861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082F01U_exact : q11EdgeS000G033082X + frequencyEdge 1 = q11EdgeS000G033082F01U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 2 + (3 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (4884114397356254593861 : Int) * 1250825601834534445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G033082X + frequencyEdge 1) = N3.frac (4884114397356254593861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082F01U = N3.frac (4884114397356254593861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4884114397356254593861 : Int) * 1250825601834534445000 = (4884114397356254593861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X + frequencyEdge 1) = q11EdgeS000G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082F01LogArgument_exact : q11EdgeS000G033082F01U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082F01LogArgument := by
  have hBridge1 : q11EdgeS000G033082F01U = N3.frac (4884114397356254593861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4884114397356254593861 : Int) * (4884114397356254593861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (23854573446462649990874713169281066058887321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082F01U * q11EdgeS000G033082F01U) = N3.frac (23854573446462649990874713169281066058887321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01U ^ 2) = (q11EdgeS000G033082F01U * q11EdgeS000G033082F01U) := pow_two q11EdgeS000G033082F01U
  have hBridge8 : (q11EdgeS000G033082F01U ^ 2) = N3.frac (23854573446462649990874713169281066058887321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23854573446462649990874713169281066058887321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082F01U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082F01LogArgument = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 = (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082F01U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082F01AtanArgument_exact : q11EdgeS000G033082F01U / q11EdgeS000G033082Y = q11EdgeS000G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G033082F01U = N3.frac (4884114397356254593861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4884114397356254593861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (4884114397356254593861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082F01U / q11EdgeS000G033082Y) = N3.frac (4884114397356254593861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082F01AtanArgument = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884114397356254593861 : Int) * 73565774825000000000 = (4884114397356254593861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082F01U / q11EdgeS000G033082Y) = q11EdgeS000G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082F01LogK : Int := 4
def q11EdgeS000G033082F01LogDown : Rat := ((1047988443041 : Rat) / 1099511627776)
def q11EdgeS000G033082F01LogUp : Rat := ((523994221521 : Rat) / 549755813888)
def q11EdgeS000G033082F01LogY : Rat := ((-51523184735 : Rat) / 2147500070817)
theorem q11EdgeS000G033082F01LogK_exact : logRed q11EdgeS000G033082F01LogArgument = q11EdgeS000G033082F01LogK := by
  have hBridge1 : q11EdgeS000G033082F01LogArgument = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (633642463299647031285866576306936964287081 : Int) * 23859985369688252594655338169281066058887321 + (-9663198995381455512287711294917302635134995 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082F01LogArgument.num = (23859985369688252594655338169281066058887321 : Int) ∧ q11EdgeS000G033082F01LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (633642463299647031285866576306936964287081) (-9663198995381455512287711294917302635134995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23859985369688252594655338169281066058887321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23859985369688252594655338169281066058887321 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23859985369688252594655338169281066058887321 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25033034979275604786257610078263328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23859985369688252594655338169281066058887321 : Int) * 1 * (25033034979275604786257610078263328400000000 : Int) = (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082F01LogArgument / pow2z (4 : Int)) = N3.frac (23859985369688252594655338169281066058887321) (25033034979275604786257610078263328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25033034979275604786257610078263328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25033034979275604786257610078263328399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23859985369688252594655338169281066058887321 : Int) * 3 ≤ (4 : Int) * 25033034979275604786257610078263328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28552183808037661361064425805210115423338037 rfl
  have hBridge42 : (q11EdgeS000G033082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25033034979275604786257610078263328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25033034979275604786257610078263328399999999 rfl
  have hInt45 : (2 : Int) * 25033034979275604786257610078263328400000000 ≤ (23859985369688252594655338169281066058887321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21513886150513548211450794351316541376661963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23859985369688252594655338169281066058887321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G033082F01LogDown_exact : rdn (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK) = q11EdgeS000G033082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogArgument = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25033034979275604786257610078263328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23859985369688252594655338169281066058887321 : Int) * 1 * (25033034979275604786257610078263328400000000 : Int) = (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK) = N3.frac (23859985369688252594655338169281066058887321) (25033034979275604786257610078263328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25033034979275604786257610078263328400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047988443041 : Int) * 25033034979275604786257610078263328400000000 ≤ (23859985369688252594655338169281066058887321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15542978030786009137113094941305719677828096 rfl
  have hInt18 : (23859985369688252594655338169281066058887321 : Int) * 1099511627776 < ((1047988443041 : Int)+1) * 25033034979275604786257610078263328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9490056948489595649144515136957608722171903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK)) = N3.frac (1047988443041) 1099511627776 := root129_rdn_cert (1047988443041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F01LogDown = N3.frac (1047988443041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047988443041 : Int) * 1099511627776 = (1047988443041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK)) = q11EdgeS000G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F01LogUp_exact : rup (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK) = q11EdgeS000G033082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogArgument = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25033034979275604786257610078263328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23859985369688252594655338169281066058887321 : Int) * 1 * (25033034979275604786257610078263328400000000 : Int) = (23859985369688252594655338169281066058887321 : Int) * 1564564686204725299141100629891458025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK) = N3.frac (23859985369688252594655338169281066058887321) (25033034979275604786257610078263328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25033034979275604786257610078263328400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047988443042 : Int)-1) * 25033034979275604786257610078263328400000000 < (23859985369688252594655338169281066058887321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15542978030786009137113094941305719677828095 rfl
  have hInt18 : (23859985369688252594655338169281066058887321 : Int) * 1099511627776 ≤ (1047988443042 : Int) * 25033034979275604786257610078263328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490056948489595649144515136957608722171904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK)) = N3.frac (1047988443042) 1099511627776 := root129_rup_cert (1047988443042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F01LogUp = N3.frac (523994221521) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047988443042 : Int) * 549755813888 = (523994221521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082F01LogArgument / pow2z q11EdgeS000G033082F01LogK)) = q11EdgeS000G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F01LogY_exact : logCoordinate q11EdgeS000G033082F01LogDown = q11EdgeS000G033082F01LogY := by
  have hBridge1 : q11EdgeS000G033082F01LogDown = N3.frac (1047988443041) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1047988443041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51523184735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082F01LogDown - (1 : Rat)) = N3.frac (-51523184735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1047988443041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147500070817 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082F01LogDown + (1 : Rat)) = N3.frac (2147500070817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51523184735 : Int) * 1099511627776 * (2147500070817 : Int) = (-51523184735 : Int) * 1099511627776 * (2147500070817 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082F01LogDown - (1 : Rat)) / (q11EdgeS000G033082F01LogDown + (1 : Rat))) = N3.frac (-51523184735) (2147500070817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082F01LogDown = ((q11EdgeS000G033082F01LogDown - (1 : Rat)) / (q11EdgeS000G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082F01LogDown = N3.frac (-51523184735) (2147500070817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt23 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51523184735 : Int) * 2147500070817 = (-51523184735 : Int) * 2147500070817 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082F01LogDown = q11EdgeS000G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082F01LogH0 : Rat := ((4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556 : Rat) / 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381)
def q11EdgeS000G033082F01LogH1 : Rat := ((351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063 : Rat) / 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829)
def q11EdgeS000G033082F01LogH2 : Rat := ((228957310058295304647745025475046729972983175724353178383009948928778403936 : Rat) / 1144315842501669922085788441412423988567244467573782103987159723525278230305)
def q11EdgeS000G033082F01LogH3 : Rat := ((7092608326732247497093253664461836835648016859607 : Rat) / 49626029867933582254917038598066869798636158811949)
def q11EdgeS000G033082F01LogH4 : Rat := ((170886241895071894271732 : Rat) / 1537252184719673338349163)
def q11EdgeS000G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F01LogP1 : Rat := ((2654638565236937020225 : Rat) / 4611756554159020015047489)
def q11EdgeS000G033082F01LogP2 : Rat := ((7047105912043223527787079105803102059050625 : Rat) / 21268298514828678109250159399171515627986925205121)
def q11EdgeS000G033082F01LogP3 : Rat := ((18707519127419159399788431627048113034172040919786142079923890625 : Rat) / 98084215071571707607353294978207770448620954363467037484613690587880991169)
def q11EdgeS000G033082F01LogP4 : Rat := ((49661701735554553300413511160787788456131191085448071293476169066632603564476312890625 : Rat) / 452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641)
def q11EdgeS000G033082F01LogP5 : Rat := ((131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625 : Rat) / 2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449)
def q11EdgeS000G033082F01LogP6 : Rat := ((349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625 : Rat) / 9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561)
theorem q11EdgeS000G033082F01LogH6_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 6 0 = q11EdgeS000G033082F01LogH6 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082F01LogH5_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 5 1 = q11EdgeS000G033082F01LogH5 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611756554159020015047489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH6)) = q11EdgeS000G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 5 0 q11EdgeS000G033082F01LogH6 q11EdgeS000G033082F01LogH5 q11EdgeS000G033082F01LogH6_exact hBridge32
theorem q11EdgeS000G033082F01LogH4_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 4 2 = q11EdgeS000G033082F01LogH4 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH4 = N3.frac (170886241895071894271732) (1537252184719673338349163) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (1 : Int) * (4611756554159020015047489 : Int) = (241330778657903365475 : Int) * 4611756554159020015047489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH5) = N3.frac (241330778657903365475) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1537252184719673338349163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4611756554159020015047489 + (241330778657903365475 : Int) * 9) * (1537252184719673338349163 : Int) = (170886241895071894271732 : Int) * 9 * 4611756554159020015047489 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH5)) = N3.frac (170886241895071894271732) (1537252184719673338349163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1537252184719673338349163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1537252184719673338349163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170886241895071894271732 : Int) * 1537252184719673338349163 = (170886241895071894271732 : Int) * 1537252184719673338349163 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH5)) = q11EdgeS000G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 4 1 q11EdgeS000G033082F01LogH5 q11EdgeS000G033082F01LogH4 q11EdgeS000G033082F01LogH5_exact hBridge32
theorem q11EdgeS000G033082F01LogH3_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 3 3 = q11EdgeS000G033082F01LogH3 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH3 = N3.frac (7092608326732247497093253664461836835648016859607) (49626029867933582254917038598066869798636158811949) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH4 = N3.frac (170886241895071894271732) (1537252184719673338349163) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1537252184719673338349163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7089432838276226036416719799723838542662308401707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (170886241895071894271732 : Int) * (7089432838276226036416719799723838542662308401707 : Int) = (453641208003065810933409248285470426529779700 : Int) * 4611756554159020015047489 * 1537252184719673338349163 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH4) = N3.frac (453641208003065810933409248285470426529779700) (7089432838276226036416719799723838542662308401707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7089432838276226036416719799723838542662308401707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49626029867933582254917038598066869798636158811949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7089432838276226036416719799723838542662308401707 + (453641208003065810933409248285470426529779700 : Int) * 7) * (49626029867933582254917038598066869798636158811949 : Int) = (7092608326732247497093253664461836835648016859607 : Int) * 7 * 7089432838276226036416719799723838542662308401707 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH4)) = N3.frac (7092608326732247497093253664461836835648016859607) (49626029867933582254917038598066869798636158811949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49626029867933582254917038598066869798636158811949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49626029867933582254917038598066869798636158811949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7092608326732247497093253664461836835648016859607 : Int) * 49626029867933582254917038598066869798636158811949 = (7092608326732247497093253664461836835648016859607 : Int) * 49626029867933582254917038598066869798636158811949 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH4)) = q11EdgeS000G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 3 2 q11EdgeS000G033082F01LogH4 q11EdgeS000G033082F01LogH3 q11EdgeS000G033082F01LogH4_exact hBridge32
theorem q11EdgeS000G033082F01LogH2_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 2 4 = q11EdgeS000G033082F01LogH2 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH2 = N3.frac (228957310058295304647745025475046729972983175724353178383009948928778403936) (1144315842501669922085788441412423988567244467573782103987159723525278230305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH3 = N3.frac (7092608326732247497093253664461836835648016859607) (49626029867933582254917038598066869798636158811949) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49626029867933582254917038598066869798636158811949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228863168500333984417157688282484797713448893514756420797431944705055646061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (7092608326732247497093253664461836835648016859607 : Int) * (228863168500333984417157688282484797713448893514756420797431944705055646061 : Int) = (18828311592264046117467438512386451906856441919351517115600844744551575 : Int) * 4611756554159020015047489 * 49626029867933582254917038598066869798636158811949 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH3) = N3.frac (18828311592264046117467438512386451906856441919351517115600844744551575) (228863168500333984417157688282484797713448893514756420797431944705055646061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228863168500333984417157688282484797713448893514756420797431944705055646061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1144315842501669922085788441412423988567244467573782103987159723525278230305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228863168500333984417157688282484797713448893514756420797431944705055646061 + (18828311592264046117467438512386451906856441919351517115600844744551575 : Int) * 5) * (1144315842501669922085788441412423988567244467573782103987159723525278230305 : Int) = (228957310058295304647745025475046729972983175724353178383009948928778403936 : Int) * 5 * 228863168500333984417157688282484797713448893514756420797431944705055646061 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH3)) = N3.frac (228957310058295304647745025475046729972983175724353178383009948928778403936) (1144315842501669922085788441412423988567244467573782103987159723525278230305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1144315842501669922085788441412423988567244467573782103987159723525278230305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1144315842501669922085788441412423988567244467573782103987159723525278230305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228957310058295304647745025475046729972983175724353178383009948928778403936 : Int) * 1144315842501669922085788441412423988567244467573782103987159723525278230305 = (228957310058295304647745025475046729972983175724353178383009948928778403936 : Int) * 1144315842501669922085788441412423988567244467573782103987159723525278230305 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH3)) = q11EdgeS000G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 2 3 q11EdgeS000G033082F01LogH3 q11EdgeS000G033082F01LogH2 q11EdgeS000G033082F01LogH3_exact hBridge32
theorem q11EdgeS000G033082F01LogH1_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 1 5 = q11EdgeS000G033082F01LogH1 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH1 = N3.frac (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063) (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH2 = N3.frac (228957310058295304647745025475046729972983175724353178383009948928778403936) (1144315842501669922085788441412423988567244467573782103987159723525278230305) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1144315842501669922085788441412423988567244467573782103987159723525278230305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (228957310058295304647745025475046729972983175724353178383009948928778403936 : Int) * (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) = (121559781014732315336054319087862358833009366733293717085209669851318770098673515523585450321120 : Int) * 4611756554159020015047489 * 1144315842501669922085788441412423988567244467573782103987159723525278230305 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH2) = N3.frac (121559781014732315336054319087862358833009366733293717085209669851318770098673515523585450321120) (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 + (121559781014732315336054319087862358833009366733293717085209669851318770098673515523585450321120 : Int) * 3) * (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) = (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063 : Int) * 3 * 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH2)) = N3.frac (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063) (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063 : Int) * 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 = (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063 : Int) * 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH2)) = q11EdgeS000G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 1 4 q11EdgeS000G033082F01LogH2 q11EdgeS000G033082F01LogH1 q11EdgeS000G033082F01LogH2_exact hBridge32
theorem q11EdgeS000G033082F01LogH0_exact : hsum (q11EdgeS000G033082F01LogY ^ 2) 0 6 = q11EdgeS000G033082F01LogH0 := by
  have hBridge1 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt2 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge6 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge8 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F01LogH0 = N3.frac (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556) (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F01LogH1 = N3.frac (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063) (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829) := rfl
  have hInt19 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2654638565236937020225 : Int) * (351941965560019875089836040887146799590297878313145809928152749877578712147514473125041351613918063 : Int) * (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) = (934278714500918663191882276261499162720342775804824443611090586686140211984459122847515929116340022471207835484523824175 : Int) * 4611756554159020015047489 * 1055461217337015428323499959704176811694394606839237548633202620623182180132247398828553298490790829 := rfl
  have hBridge23 : ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH1) = N3.frac (934278714500918663191882276261499162720342775804824443611090586686140211984459122847515929116340022471207835484523824175) (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 + (934278714500918663191882276261499162720342775804824443611090586686140211984459122847515929116340022471207835484523824175 : Int) * 1) * (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) = (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556 : Int) * 1 * 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH1)) = N3.frac (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556) (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556 : Int) * 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 = (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556 : Int) * 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F01LogY ^ 2) * q11EdgeS000G033082F01LogH1)) = q11EdgeS000G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 0 5 q11EdgeS000G033082F01LogH1 q11EdgeS000G033082F01LogH0 q11EdgeS000G033082F01LogH1_exact hBridge32
theorem q11EdgeS000G033082F01LogP0_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F01LogP0 := by
  have hBridge1 : q11EdgeS000G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082F01LogP1_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F01LogP1 := by
  have hBridge1 : q11EdgeS000G033082F01LogP1 = N3.frac (2654638565236937020225) (4611756554159020015047489) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2654638565236937020225 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 1 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP0 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2654638565236937020225 : Int) * 4611756554159020015047489 = (2654638565236937020225 : Int) * 4611756554159020015047489 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP0 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 0 q11EdgeS000G033082F01LogP0 q11EdgeS000G033082F01LogP1 q11EdgeS000G033082F01LogP0_exact hBridge19
theorem q11EdgeS000G033082F01LogP2_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F01LogP2 := by
  have hBridge1 : q11EdgeS000G033082F01LogP2 = N3.frac (7047105912043223527787079105803102059050625) (21268298514828678109250159399171515627986925205121) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP1 = N3.frac (2654638565236937020225) (4611756554159020015047489) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21268298514828678109250159399171515627986925205121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2654638565236937020225 : Int) * (2654638565236937020225 : Int) * (21268298514828678109250159399171515627986925205121 : Int) = (7047105912043223527787079105803102059050625 : Int) * 4611756554159020015047489 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP1 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (7047105912043223527787079105803102059050625) (21268298514828678109250159399171515627986925205121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21268298514828678109250159399171515627986925205121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21268298514828678109250159399171515627986925205121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7047105912043223527787079105803102059050625 : Int) * 21268298514828678109250159399171515627986925205121 = (7047105912043223527787079105803102059050625 : Int) * 21268298514828678109250159399171515627986925205121 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP1 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 1 q11EdgeS000G033082F01LogP1 q11EdgeS000G033082F01LogP2 q11EdgeS000G033082F01LogP1_exact hBridge19
theorem q11EdgeS000G033082F01LogP3_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F01LogP3 := by
  have hBridge1 : q11EdgeS000G033082F01LogP3 = N3.frac (18707519127419159399788431627048113034172040919786142079923890625) (98084215071571707607353294978207770448620954363467037484613690587880991169) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP2 = N3.frac (7047105912043223527787079105803102059050625) (21268298514828678109250159399171515627986925205121) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (21268298514828678109250159399171515627986925205121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98084215071571707607353294978207770448620954363467037484613690587880991169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7047105912043223527787079105803102059050625 : Int) * (2654638565236937020225 : Int) * (98084215071571707607353294978207770448620954363467037484613690587880991169 : Int) = (18707519127419159399788431627048113034172040919786142079923890625 : Int) * 21268298514828678109250159399171515627986925205121 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP2 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (18707519127419159399788431627048113034172040919786142079923890625) (98084215071571707607353294978207770448620954363467037484613690587880991169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98084215071571707607353294978207770448620954363467037484613690587880991169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98084215071571707607353294978207770448620954363467037484613690587880991169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18707519127419159399788431627048113034172040919786142079923890625 : Int) * 98084215071571707607353294978207770448620954363467037484613690587880991169 = (18707519127419159399788431627048113034172040919786142079923890625 : Int) * 98084215071571707607353294978207770448620954363467037484613690587880991169 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP2 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 2 q11EdgeS000G033082F01LogP2 q11EdgeS000G033082F01LogP3 q11EdgeS000G033082F01LogP2_exact hBridge19
theorem q11EdgeS000G033082F01LogP4_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F01LogP4 := by
  have hBridge1 : q11EdgeS000G033082F01LogP4 = N3.frac (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625) (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP3 = N3.frac (18707519127419159399788431627048113034172040919786142079923890625) (98084215071571707607353294978207770448620954363467037484613690587880991169) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (98084215071571707607353294978207770448620954363467037484613690587880991169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18707519127419159399788431627048113034172040919786142079923890625 : Int) * (2654638565236937020225 : Int) * (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 : Int) = (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625 : Int) * 98084215071571707607353294978207770448620954363467037484613690587880991169 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP3 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625) (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625 : Int) * 452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 = (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625 : Int) * 452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP3 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 3 q11EdgeS000G033082F01LogP3 q11EdgeS000G033082F01LogP4 q11EdgeS000G033082F01LogP3_exact hBridge19
theorem q11EdgeS000G033082F01LogP5_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F01LogP5 := by
  have hBridge1 : q11EdgeS000G033082F01LogP5 = N3.frac (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625) (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP4 = N3.frac (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625) (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49661701735554553300413511160787788456131191085448071293476169066632603564476312890625 : Int) * (2654638565236937020225 : Int) * (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 : Int) = (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625 : Int) * 452340521715863754995785697016075776440454831502530377985658265981363791485248885212237127924624641 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP4 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625) (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625 : Int) * 2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 = (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625 : Int) * 2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP4 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 4 q11EdgeS000G033082F01LogP4 q11EdgeS000G033082F01LogP5 q11EdgeS000G033082F01LogP4_exact hBridge19
theorem q11EdgeS000G033082F01LogP6_exact : (q11EdgeS000G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F01LogP6 := by
  have hBridge1 : q11EdgeS000G033082F01LogP6 = N3.frac (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625) (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561) := rfl
  have hBridge2 : q11EdgeS000G033082F01LogP5 = N3.frac (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625) (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449) := rfl
  have hBridge3 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hInt4 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge8 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge10 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge9.trans hBridge8
  have hInt11 : (2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131833868642497244481150743971416095611474510015178037907997420683992569089311532791860483192024443837890625 : Int) * (2654638565236937020225 : Int) * (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 : Int) = (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625 : Int) * 2086084365734845194442710609686496525697183052099054334719192438882288419601777325934358390807550316697621772249202114576449 * 4611756554159020015047489 := rfl
  have hBridge15 : (q11EdgeS000G033082F01LogP5 * (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625) (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625 : Int) * 9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 = (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625 : Int) * 9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 := rfl
  have hBridge19 : (q11EdgeS000G033082F01LogP5 * (q11EdgeS000G033082F01LogY ^ 2)) = q11EdgeS000G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01LogY ^ 2) 5 q11EdgeS000G033082F01LogP5 q11EdgeS000G033082F01LogP6 q11EdgeS000G033082F01LogP5_exact hBridge19
def q11EdgeS000G033082F01LogPositive : QI := ⟨((187232754673 : Rat) / 68719476736), ((1497862037385 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082F01LogPositive_exact : logPos q11EdgeS000G033082F01LogArgument q11EdgeS000G033082F01LogK = q11EdgeS000G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082F01LogArgument q11EdgeS000G033082F01LogK q11EdgeS000G033082F01LogDown q11EdgeS000G033082F01LogUp q11EdgeS000G033082F01LogY q11EdgeS000G033082F01LogH0 q11EdgeS000G033082F01LogP6 q11EdgeS000G033082F01LogPositive
    q11EdgeS000G033082F01LogDown_exact q11EdgeS000G033082F01LogUp_exact q11EdgeS000G033082F01LogY_exact q11EdgeS000G033082F01LogH0_exact q11EdgeS000G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01LogDown = N3.frac (1047988443041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082F01LogUp = N3.frac (523994221521) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G033082F01LogY = N3.frac (-51523184735) (2147500070817) := rfl
  have hBridge7 : q11EdgeS000G033082F01LogH0 = N3.frac (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556) (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381) := rfl
  have hBridge8 : q11EdgeS000G033082F01LogP6 = N3.frac (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625) (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1047988443041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047988443040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147500070817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147500070816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51523184735 : Int) * 1 < (0 : Int) * 2147500070817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51523184734 rfl
  have hBridge16 : q11EdgeS000G033082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082F01LogY) = N3.frac (51523184735) (2147500070817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51523184735) (2147500070817))
  have hInt18 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51523184735 : Int) * (4868464465429139705696183304878086725789480797673598272121726781312025785949464886303017094480067078983588676416956124502556 : Int) * (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) = (-250838794028088586108707984201656489026202707858271962006704529360736450246557846711386120946759444885663275408284968289134852767682660 : Int) * 2147500070817 * 4867530186714638787032991422601825226626760454897793447678115690725339645737480427180169578550950738961117468581471600678381 := rfl
  have hBridge22 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0) = N3.frac (-250838794028088586108707984201656489026202707858271962006704529360736450246557846711386120946759444885663275408284968289134852767682660) (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-250838794028088586108707984201656489026202707858271962006704529360736450246557846711386120946759444885663275408284968289134852767682660 : Int) * (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) = (-501677588056177172217415968403312978052405415716543924013409058721472900493115693422772241893518889771326550816569936578269705535365320 : Int) * 1 * 10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) = N3.frac (-501677588056177172217415968403312978052405415716543924013409058721472900493115693422772241893518889771326550816569936578269705535365320) (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20660052877523989935880334040317381235989458585100849395843250620537616993931234724412512132858114654137190097670827807247949219693441083238649317589730900290337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51523184735 : Int) * (349971271902753707106783543435099608527576703068556824493140078693038353631764304924598873257513187056188029585265792636962890625 : Int) * (20660052877523989935880334040317381235989458585100849395843250620537616993931234724412512132858114654137190097670827807247949219693441083238649317589730900290337 : Int) = (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 2147500070817 * 9620513246206334518876061661034376058914109066812753253254716407356631047337226470375853401746823889467922103478923494845645674137066997845855986561 := rfl
  have hBridge32 : ((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) = N3.frac (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375) (20660052877523989935880334040317381235989458585100849395843250620537616993931234724412512132858114654137190097670827807247949219693441083238649317589730900290337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147500070817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51523184735 : Int) * (-51523184735 : Int) * (4611756554159020015047489 : Int) = (2654638565236937020225 : Int) * 2147500070817 * 2147500070817 := rfl
  have hBridge37 : (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) = N3.frac (2654638565236937020225) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082F01LogY ^ 2) = (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogY) := pow_two q11EdgeS000G033082F01LogY
  have hBridge39 : (q11EdgeS000G033082F01LogY ^ 2) = N3.frac (2654638565236937020225) (4611756554159020015047489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4611756554159020015047489 - (2654638565236937020225 : Int) * 1) * (4611756554159020015047489 : Int) = (4609101915593783078027264 : Int) * 1 * 4611756554159020015047489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2)) = N3.frac (4609101915593783078027264) (4611756554159020015047489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20660052877523989935880334040317381235989458585100849395843250620537616993931234724412512132858114654137190097670827807247949219693441083238649317589730900290337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4611756554159020015047489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20648160451615460852882249610165215100735998396620393835027884380316350183209105502308379768668438858475362230744226925731335523020185206977482756452120015142912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609101915593783078027264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 4611756554159020015047489 * (20648160451615460852882249610165215100735998396620393835027884380316350183209105502308379768668438858475362230744226925731335523020185206977482756452120015142912 : Int) = (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 20660052877523989935880334040317381235989458585100849395843250620537616993931234724412512132858114654137190097670827807247949219693441083238649317589730900290337 * (4609101915593783078027264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))) = N3.frac (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375) (20648160451615460852882249610165215100735998396620393835027884380316350183209105502308379768668438858475362230744226925731335523020185206977482756452120015142912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20648160451615460852882249610165215100735998396620393835027884380316350183209105502308379768668438858475362230744226925731335523020185206977482756452120015142912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * (10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 : Int) = (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 1 * 20648160451615460852882249610165215100735998396620393835027884380316350183209105502308379768668438858475362230744226925731335523020185206977482756452120015142912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2)))) = N3.frac (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375) (10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G033082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G033082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((523994221521 : Int) * 1099511627776 - (1047988443041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047988443041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1047988443041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1047988443041 : Int) = (1 : Int) * 1099511627776 * (1047988443041 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) / q11EdgeS000G033082F01LogDown) = N3.frac (1) (1047988443041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-501677588056177172217415968403312978052405415716543924013409058721472900493115693422772241893518889771326550816569936578269705535365320 : Int) * 10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 - (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277) * (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) = (-3468424698180292491816022529928288898696132725765469768443264590011280754950101945598373921363242809551764507670652726511826913604587763658373996844737062392345 : Int) * 10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 * 10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) = N3.frac (-3468424698180292491816022529928288898696132725765469768443264590011280754950101945598373921363242809551764507670652726511826913604587763658373996844737062392345) (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3468424698180292491816022529928288898696132725765469768443264590011280754950101945598373921363242809551764507670652726511826913604587763658373996844737062392345 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) * (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Int) = (93890463882843227240489810804184052122544163813910249579270617345237975014997532735540010507566913857211471467052551117759627918157805225735845946230981263468213571253620240403 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogK : Rat) * L2.lo)) = N3.frac (93890463882843227240489810804184052122544163813910249579270617345237975014997532735540010507566913857211471467052551117759627918157805225735845946230981263468213571253620240403) (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-501677588056177172217415968403312978052405415716543924013409058721472900493115693422772241893518889771326550816569936578269705535365320 : Int) * 10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 + (18031634494188494206468890880064533613292515814083494638205029014733852452609650446608977992619703163394586673217294868110441803011474609375 : Int) * 10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277) * (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) = (-3468424698180292491563579647009649979805568253444566297857169368614111830015231539392099987026707703299238815773976882224302700179545635504827811602576417861095 : Int) * 10453021420673572027723924061352773248574425150920306563385792030053785759317616909560565581556235756161678244788166034990897542740907277 * 10324080225807730426441124805082607550367999198310196917513942190158175091604552751154189884334219429237681115372113462865667761510092603488741378226060007571456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) = N3.frac (-3468424698180292491563579647009649979805568253444566297857169368614111830015231539392099987026707703299238815773976882224302700179545635504827811602576417861095) (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047988443041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3468424698180292491563579647009649979805568253444566297857169368614111830015231539392099987026707703299238815773976882224302700179545635504827811602576417861095 : Int) * 1047988443041 + (1 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) * (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) = (-3468424698111333179979046475578367303335351049801894935842138204210344337714218866433749100263362983062622234616733635811748682026938050321454050646032295505383 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 * 1047988443041 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) / q11EdgeS000G033082F01LogDown)) = N3.frac (-3468424698111333179979046475578367303335351049801894935842138204210344337714218866433749100263362983062622234616733635811748682026938050321454050646032295505383) (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3468424698111333179979046475578367303335351049801894935842138204210344337714218866433749100263362983062622234616733635811748682026938050321454050646032295505383 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192) * (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Int) = (93890463882876109602915638927597394620990215015971849236334783587529245238103093734689835471930396954059701633399710138526235823931000916986245842624274338927048581110001504237 : Int) * 72268561580654112985087873635578252852575994388171378422597595331107225641231869258079329190339536004663767807604794240059674330570648224421189647582420053000192 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) / q11EdgeS000G033082F01LogDown)) + ((q11EdgeS000G033082F01LogK : Rat) * L2.hi)) = N3.frac (93890463882876109602915638927597394620990215015971849236334783587529245238103093734689835471930396954059701633399710138526235823931000916986245842624274338927048581110001504237) (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995724074768 : Int) * 34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 ≤ (93890463882843227240489810804184052122544163813910249579270617345237975014997532735540010507566913857211471467052551117759627918157805225735845946230981263468213571253620240403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31280816666470230052769035860673028747517460480135705027069799687211621766481428952514913319590709270251183045905901196153967316232125670308004663045666835882151458442972233728 rfl
  have hInt115 : (93890463882843227240489810804184052122544163813910249579270617345237975014997532735540010507566913857211471467052551117759627918157805225735845946230981263468213571253620240403 : Int) * 1099511627776 < ((2995724074768 : Int)+1) * 34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3179518865076416535121528884075207361537102273623382737001471890197753253179458411910425993124599875039080991991587512370581371974856095639904524072110060117848541557027766271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogK : Rat) * L2.lo))) = N3.frac (2995724074768) 1099511627776 := root129_rdn_cert (2995724074768 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995724074770 : Int)-1) * 34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 < (93890463882876109602915638927597394620990215015971849236334783587529245238103093734689835471930396954059701633399710138526235823931000916986245842624274338927048581110001504237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32975020970866243503882098859341300336653823687441419604942263031276306799705540260864065555534405550032989844223658350266240984141854798691516362700769707688918837432430886911 rfl
  have hInt119 : (93890463882876109602915638927597394620990215015971849236334783587529245238103093734689835471930396954059701633399710138526235823931000916986245842624274338927048581110001504237 : Int) * 1099511627776 ≤ (2995724074770 : Int) * 34460335531546646587890564744748236109054562753759087764071271577409375019660887364425339312715309145290264037897488708524548688206981765947909187117776896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1485314560680403084008465885406935772400739066317668159129008546133068219955347103561273757180903595257274193673830358258307704065126967256392824417007188311081162567569113088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) / q11EdgeS000G033082F01LogDown)) + ((q11EdgeS000G033082F01LogK : Rat) * L2.hi))) = N3.frac (2995724074770) 1099511627776 := root129_rup_cert (2995724074770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082F01LogPositive.lo = N3.frac (187232754673) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G033082F01LogPositive.hi = N3.frac (1497862037385) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995724074768 : Int) * 68719476736 = (187232754673 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogK : Rat) * L2.lo))) = q11EdgeS000G033082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995724074770 : Int) * 549755813888 = (1497862037385 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082F01LogY * q11EdgeS000G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F01LogY) * q11EdgeS000G033082F01LogP6) / ((1 : Rat) - (q11EdgeS000G033082F01LogY ^ 2))))) + ((q11EdgeS000G033082F01LogUp - q11EdgeS000G033082F01LogDown) / q11EdgeS000G033082F01LogDown)) + ((q11EdgeS000G033082F01LogK : Rat) * L2.hi))) = q11EdgeS000G033082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082F01LogValue : QI := ⟨((187232754673 : Rat) / 68719476736), ((1497862037385 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082F01LogValue_exact : logI q11EdgeS000G033082F01LogArgument = q11EdgeS000G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082F01LogArgument q11EdgeS000G033082F01LogK q11EdgeS000G033082F01LogPositive q11EdgeS000G033082F01LogValue q11EdgeS000G033082F01LogK_exact q11EdgeS000G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01LogArgument = N3.frac (23859985369688252594655338169281066058887321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (23859985369688252594655338169281066058887321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23859985369688252594655338169281066058887320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F01LogPositive.lo = N3.frac (187232754673) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G033082F01LogPositive.hi = N3.frac (1497862037385) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G033082F01LogValue.lo = N3.frac (187232754673) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G033082F01LogValue.hi = N3.frac (1497862037385) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187232754673 : Int) * 68719476736 = (187232754673 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G033082F01LogPositive.lo = q11EdgeS000G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497862037385 : Int) * 549755813888 = (1497862037385 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G033082F01LogPositive.hi = q11EdgeS000G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082F01AtanMagnitude : Rat := ((4884114397356254593861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082F01AtanReduced : Rat := ((73565774825000000000 : Rat) / 4884114397356254593861)
def q11EdgeS000G033082F01AtanRatio : Rat := ((73565774825000000000 : Rat) / 4884114397356254593861)
def q11EdgeS000G033082F01AtanDown : Rat := ((16561124135 : Rat) / 1099511627776)
def q11EdgeS000G033082F01AtanUp : Rat := ((2070140517 : Rat) / 137438953472)
def q11EdgeS000G033082F01AtanIndex : Nat := 0
theorem q11EdgeS000G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082F01AtanArgument = q11EdgeS000G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082F01AtanArgument = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (4884114397356254593861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884114397356254593861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082F01AtanMagnitude = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884114397356254593861 : Int) * 73565774825000000000 = (4884114397356254593861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082F01AtanArgument = q11EdgeS000G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082F01AtanMagnitude = q11EdgeS000G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G033082F01AtanMagnitude = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (4884114397356254593861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4810548622531254593860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (4884114397356254593861 : Int) = (73565774825000000000 : Int) * 1 * (4884114397356254593861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082F01AtanMagnitude) = N3.frac (73565774825000000000) (4884114397356254593861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082F01AtanReduced = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hInt14 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 4884114397356254593861 = (73565774825000000000 : Int) * 4884114397356254593861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082F01AtanMagnitude) = q11EdgeS000G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082F01AtanIndex_exact : atIdx q11EdgeS000G033082F01AtanReduced = q11EdgeS000G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G033082F01AtanReduced = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4884114397356254593861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884114397356254593860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 4884114397356254593861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295588198756254593860 rfl
  have hBridge13 : q11EdgeS000G033082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082F01AtanIndex]
theorem q11EdgeS000G033082F01AtanRatio_exact : (q11EdgeS000G033082F01AtanReduced - (q11EdgeS000G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082F01AtanReduced * ((q11EdgeS000G033082F01AtanIndex : Rat) / 4)) = q11EdgeS000G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G033082F01AtanReduced = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 4884114397356254593861) * (4884114397356254593861 : Int) = (73565774825000000000 : Int) * 4884114397356254593861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082F01AtanReduced - ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (4884114397356254593861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884114397356254593861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082F01AtanReduced * ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082F01AtanReduced * ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (4884114397356254593861 : Int) = (73565774825000000000 : Int) * 4884114397356254593861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F01AtanReduced - ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F01AtanReduced * ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (4884114397356254593861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082F01AtanRatio = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hInt35 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4884114397356254593861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 4884114397356254593861 = (73565774825000000000 : Int) * 4884114397356254593861 := rfl
  have hBridge38 : ((q11EdgeS000G033082F01AtanReduced - ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F01AtanReduced * ((q11EdgeS000G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082F01AtanDown_exact : rdn q11EdgeS000G033082F01AtanRatio = q11EdgeS000G033082F01AtanDown := by
  have hBridge1 : q11EdgeS000G033082F01AtanRatio = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hInt2 : 0 < (4884114397356254593861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16561124135 : Int) * 4884114397356254593861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2280783391603970064765 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((16561124135 : Int)+1) * 4884114397356254593861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2603331005752284529095 rfl
  have hBridge5 : (rdn q11EdgeS000G033082F01AtanRatio) = N3.frac (16561124135) 1099511627776 := root129_rdn_cert (16561124135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16561124135 : Int) * 1099511627776 = (16561124135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082F01AtanRatio) = q11EdgeS000G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082F01AtanUp_exact : rup q11EdgeS000G033082F01AtanRatio = q11EdgeS000G033082F01AtanUp := by
  have hBridge1 : q11EdgeS000G033082F01AtanRatio = N3.frac (73565774825000000000) (4884114397356254593861) := rfl
  have hInt2 : 0 < (4884114397356254593861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16561124136 : Int)-1) * 4884114397356254593861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2280783391603970064764 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (16561124136 : Int) * 4884114397356254593861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2603331005752284529096 rfl
  have hBridge5 : (rup q11EdgeS000G033082F01AtanRatio) = N3.frac (16561124136) 1099511627776 := root129_rup_cert (16561124136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F01AtanUp = N3.frac (2070140517) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16561124136 : Int) * 137438953472 = (2070140517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082F01AtanRatio) = q11EdgeS000G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082F01AtanH0 : Rat := ((1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G033082F01AtanH1 : Rat := ((493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G033082F01AtanH2 : Rat := ((1224226631498025305276501960025385084593536863667987939223137619131841095893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G033082F01AtanH3 : Rat := ((144663135706886354760232890529963591129114327848799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G033082F01AtanH4 : Rat := ((13295715578267387006283911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F01AtanP1 : Rat := ((274270832614879498225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G033082F01AtanP2 : Rat := ((75224489623259247493903343737427778150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G033082F01AtanP3 : Rat := ((20631883402000676795628150402588682997202628451432918470140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G033082F01AtanP4 : Rat := ((5658723839079838202958908882745371032655579720344919401861818066917402145187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G033082F01AtanP5 : Rat := ((1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G033082F01AtanP6 : Rat := ((425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G033082F01AtanH6_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 6 0 = q11EdgeS000G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082F01AtanH5_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 5 1 = q11EdgeS000G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-274270832614879498225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH6)) = q11EdgeS000G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 5 0 q11EdgeS000G033082F01AtanH6 q11EdgeS000G033082F01AtanH5 q11EdgeS000G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_435695536dc53d68 : q11EdgeS000G033082F01AtanH4 = N3.frac (13295715578267387006283911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanH4_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 4 2 = q11EdgeS000G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH4 = N3.frac (13295715578267387006283911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_435695536dc53d68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274270832614879498225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-274270832614879498225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH5) = N3.frac (-274270832614879498225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-274270832614879498225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295715578267387006283911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH5)) = N3.frac (13295715578267387006283911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295715578267387006283911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295715578267387006283911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH5)) = q11EdgeS000G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 4 1 q11EdgeS000G033082F01AtanH5 q11EdgeS000G033082F01AtanH4 q11EdgeS000G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cb2c4c6b92546fcc : q11EdgeS000G033082F01AtanH3 = N3.frac (144663135706886354760232890529963591129114327848799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanH3_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 3 3 = q11EdgeS000G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH3 = N3.frac (144663135706886354760232890529963591129114327848799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb2c4c6b92546fcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH4 = N3.frac (13295715578267387006283911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_435695536dc53d68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-274270832614879498225 : Int) * (13295715578267387006283911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3646626981862020275986844135489688117570557975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH4) = N3.frac (-3646626981862020275986844135489688117570557975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3646626981862020275986844135489688117570557975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144663135706886354760232890529963591129114327848799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH4)) = N3.frac (144663135706886354760232890529963591129114327848799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144663135706886354760232890529963591129114327848799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144663135706886354760232890529963591129114327848799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH4)) = q11EdgeS000G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 3 2 q11EdgeS000G033082F01AtanH4 q11EdgeS000G033082F01AtanH3 q11EdgeS000G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46b860356ec1600e : q11EdgeS000G033082F01AtanH2 = N3.frac (1224226631498025305276501960025385084593536863667987939223137619131841095893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanH2_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 2 4 = q11EdgeS000G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH2 = N3.frac (1224226631498025305276501960025385084593536863667987939223137619131841095893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46b860356ec1600e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH3 = N3.frac (144663135706886354760232890529963591129114327848799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb2c4c6b92546fcc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-274270832614879498225 : Int) * (144663135706886354760232890529963591129114327848799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-39676878679007024944641597891489374981895373363199751027095672788881775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH3) = N3.frac (-39676878679007024944641597891489374981895373363199751027095672788881775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-39676878679007024944641597891489374981895373363199751027095672788881775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224226631498025305276501960025385084593536863667987939223137619131841095893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH3)) = N3.frac (1224226631498025305276501960025385084593536863667987939223137619131841095893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224226631498025305276501960025385084593536863667987939223137619131841095893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224226631498025305276501960025385084593536863667987939223137619131841095893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH3)) = q11EdgeS000G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 2 3 q11EdgeS000G033082F01AtanH3 q11EdgeS000G033082F01AtanH2 q11EdgeS000G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77cb97a7f9fdfabc : q11EdgeS000G033082F01AtanH1 = N3.frac (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanH1_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 1 5 = q11EdgeS000G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH1 = N3.frac (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77cb97a7f9fdfabc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH2 = N3.frac (1224226631498025305276501960025385084593536863667987939223137619131841095893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46b860356ec1600e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-274270832614879498225 : Int) * (1224226631498025305276501960025385084593536863667987939223137619131841095893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-67153931506054532744885592482512215667099505299632549733381609102932766124854501227824389657985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH2) = N3.frac (-67153931506054532744885592482512215667099505299632549733381609102932766124854501227824389657985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-67153931506054532744885592482512215667099505299632549733381609102932766124854501227824389657985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH2)) = N3.frac (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH2)) = q11EdgeS000G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 1 4 q11EdgeS000G033082F01AtanH2 q11EdgeS000G033082F01AtanH1 q11EdgeS000G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d658341c9565d07 : q11EdgeS000G033082F01AtanH0 = N3.frac (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanH0_exact : hsum (-q11EdgeS000G033082F01AtanDown ^ 2) 0 6 = q11EdgeS000G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge8 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (-274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F01AtanH0 = N3.frac (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d658341c9565d07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F01AtanH1 = N3.frac (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77cb97a7f9fdfabc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-274270832614879498225 : Int) * (493345851366224174500505128532684026257557645159087157308033229797829823889203112554076417692691071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-135310377421310890578216077152661620515986066203463376464821265804903091692220933804129511914512606251328469986417848975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH1) = N3.frac (-135310377421310890578216077152661620515986066203463376464821265804903091692220933804129511914512606251328469986417848975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-135310377421310890578216077152661620515986066203463376464821265804903091692220933804129511914512606251328469986417848975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH1)) = N3.frac (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F01AtanDown ^ 2)) * q11EdgeS000G033082F01AtanH1)) = q11EdgeS000G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F01AtanDown ^ 2) 0 5 q11EdgeS000G033082F01AtanH1 q11EdgeS000G033082F01AtanH0 q11EdgeS000G033082F01AtanH1_exact hBridge33
theorem q11EdgeS000G033082F01AtanP0_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a2d0b7624215a3c4 : q11EdgeS000G033082F01AtanP1 = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP1_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP1 = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2d0b7624215a3c4
  have hBridge2 : q11EdgeS000G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP0 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274270832614879498225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (274270832614879498225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP0 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 0 q11EdgeS000G033082F01AtanP0 q11EdgeS000G033082F01AtanP1 q11EdgeS000G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bbcdced64e57675a : q11EdgeS000G033082F01AtanP2 = N3.frac (75224489623259247493903343737427778150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP2_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP2 = N3.frac (75224489623259247493903343737427778150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbcdced64e57675a
  have hBridge2 : q11EdgeS000G033082F01AtanP1 = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2d0b7624215a3c4
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274270832614879498225 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (75224489623259247493903343737427778150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP1 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (75224489623259247493903343737427778150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75224489623259247493903343737427778150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (75224489623259247493903343737427778150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP1 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 1 q11EdgeS000G033082F01AtanP1 q11EdgeS000G033082F01AtanP2 q11EdgeS000G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5171dd8d8001da50 : q11EdgeS000G033082F01AtanP3 = N3.frac (20631883402000676795628150402588682997202628451432918470140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP3_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP3 = N3.frac (20631883402000676795628150402588682997202628451432918470140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5171dd8d8001da50
  have hBridge2 : q11EdgeS000G033082F01AtanP2 = N3.frac (75224489623259247493903343737427778150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bbcdced64e57675a
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75224489623259247493903343737427778150625 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20631883402000676795628150402588682997202628451432918470140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP2 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (20631883402000676795628150402588682997202628451432918470140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20631883402000676795628150402588682997202628451432918470140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20631883402000676795628150402588682997202628451432918470140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP2 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 2 q11EdgeS000G033082F01AtanP2 q11EdgeS000G033082F01AtanP3 q11EdgeS000G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ad238612327d46c : q11EdgeS000G033082F01AtanP4 = N3.frac (5658723839079838202958908882745371032655579720344919401861818066917402145187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP4_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP4 = N3.frac (5658723839079838202958908882745371032655579720344919401861818066917402145187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad238612327d46c
  have hBridge2 : q11EdgeS000G033082F01AtanP3 = N3.frac (20631883402000676795628150402588682997202628451432918470140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5171dd8d8001da50
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20631883402000676795628150402588682997202628451432918470140625 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5658723839079838202958908882745371032655579720344919401861818066917402145187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP3 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (5658723839079838202958908882745371032655579720344919401861818066917402145187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5658723839079838202958908882745371032655579720344919401861818066917402145187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5658723839079838202958908882745371032655579720344919401861818066917402145187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP3 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 3 q11EdgeS000G033082F01AtanP3 q11EdgeS000G033082F01AtanP4 q11EdgeS000G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b26de293a0271dd : q11EdgeS000G033082F01AtanP5 = N3.frac (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP5_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP5 = N3.frac (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b26de293a0271dd
  have hBridge2 : q11EdgeS000G033082F01AtanP4 = N3.frac (5658723839079838202958908882745371032655579720344919401861818066917402145187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ad238612327d46c
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5658723839079838202958908882745371032655579720344919401861818066917402145187890625 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP4 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP4 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 4 q11EdgeS000G033082F01AtanP4 q11EdgeS000G033082F01AtanP5 q11EdgeS000G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2acf5297df0dec94 : q11EdgeS000G033082F01AtanP6 = N3.frac (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanP6_exact : (q11EdgeS000G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G033082F01AtanP6 = N3.frac (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2acf5297df0dec94
  have hBridge2 : q11EdgeS000G033082F01AtanP5 = N3.frac (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b26de293a0271dd
  have hBridge3 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16561124135 : Int) * (16561124135 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (274270832614879498225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F01AtanDown ^ 2) = (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanDown) := pow_two q11EdgeS000G033082F01AtanDown
  have hBridge10 : (q11EdgeS000G033082F01AtanDown ^ 2) = N3.frac (274270832614879498225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1552022898882094613118181361032322961391114120342041319013753055990929385411679261597418785846181640625 : Int) * (274270832614879498225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F01AtanP5 * (q11EdgeS000G033082F01AtanDown ^ 2)) = N3.frac (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F01AtanP5 * (q11EdgeS000G033082F01AtanDown ^ 2)) = q11EdgeS000G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F01AtanDown ^ 2) 5 q11EdgeS000G033082F01AtanP5 q11EdgeS000G033082F01AtanP6 q11EdgeS000G033082F01AtanP5_exact hBridge19
def q11EdgeS000G033082F01AtanSeries : QI := ⟨((465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Rat) / (9009 * 2 ^ 520)), ((465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G033082F01AtanShifted : QI := ⟨((465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Rat) / (9009 * 2 ^ 520)), ((465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G033082F01AtanPositive : QI := ⟨((4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G033082F01AtanValue : QI := ⟨((106909309643 : Rat) / 68719476736), ((855274477145 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_593060b662f4c1c0 : q11EdgeS000G033082F01AtanSeries.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dea37c81c60633c : q11EdgeS000G033082F01AtanSeries.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanSeries_exact : atser q11EdgeS000G033082F01AtanRatio = q11EdgeS000G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082F01AtanRatio q11EdgeS000G033082F01AtanDown q11EdgeS000G033082F01AtanUp q11EdgeS000G033082F01AtanH0 q11EdgeS000G033082F01AtanP6 q11EdgeS000G033082F01AtanSeries
    q11EdgeS000G033082F01AtanDown_exact q11EdgeS000G033082F01AtanUp_exact q11EdgeS000G033082F01AtanH0_exact q11EdgeS000G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01AtanDown = N3.frac (16561124135) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082F01AtanUp = N3.frac (2070140517) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G033082F01AtanH0 = N3.frac (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d658341c9565d07
  have hBridge7 : q11EdgeS000G033082F01AtanP6 = N3.frac (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2acf5297df0dec94
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16561124135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16561124135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (16561124135 : Int) * (1789363855136806341740973770120934567289970128364448431015182112816863898965978726944540100311221004578829569707127595060593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (29633876927602807233027498622751751331101705836285514986848415039991657552175671838697797861739483190249399896928375696082493519712055 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) = N3.frac (29633876927602807233027498622751751331101705836285514986848415039991657552175671838697797861739483190249399896928375696082493519712055) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16561124135 : Int) * (425674612713751020740973965368310455409547057699474095433906101716568417931872924248810678872121437593632649219707275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) = N3.frac (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat)) = N3.frac (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((29633876927602807233027498622751751331101705836285514986848415039991657552175671838697797861739483190249399896928375696082493519712055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) - ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat))) = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((29633876927602807233027498622751751331101705836285514986848415039991657552175671838697797861739483190249399896928375696082493519712055 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7049650102270479875974229521267780447255891086684998018697755638462026155590307471530005278914824918782805989316483076106771240234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (465727066389796545883174239972199643572748312983043513484722281113771179773931483804860749472452166961068713064023758541139950760147708503086739333963234393715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) + ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat))) = N3.frac (465727066389796545883174239972199643572748312983043513484722281113771179773931483804860749472452166961068713064023758541139950760147708503086739333963234393715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2070140517 : Int) * 1099511627776 - (16561124135 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G033082F01AtanUp - q11EdgeS000G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((465727066389796545883174239972199643572748312983043513484722281113771179773931483804860749472452166961068713064023758541139950760147708503086739333963234393715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) + ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F01AtanUp - q11EdgeS000G033082F01AtanDown)) = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082F01AtanSeries.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_593060b662f4c1c0
  have hBridge52 : q11EdgeS000G033082F01AtanSeries.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dea37c81c60633c
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) - ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat))) = q11EdgeS000G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanH0) + ((q11EdgeS000G033082F01AtanDown * q11EdgeS000G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F01AtanUp - q11EdgeS000G033082F01AtanDown)) = q11EdgeS000G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_112c012d732d2635 : q11EdgeS000G033082F01AtanShifted.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02e748f47dd9f837 : q11EdgeS000G033082F01AtanShifted.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanShifted_exact : atanS q11EdgeS000G033082F01AtanReduced = q11EdgeS000G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082F01AtanReduced q11EdgeS000G033082F01AtanRatio q11EdgeS000G033082F01AtanIndex q11EdgeS000G033082F01AtanSeries q11EdgeS000G033082F01AtanShifted
    q11EdgeS000G033082F01AtanIndex_exact q11EdgeS000G033082F01AtanRatio_exact q11EdgeS000G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01AtanSeries.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_593060b662f4c1c0
  have hBridge5 : q11EdgeS000G033082F01AtanSeries.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dea37c81c60633c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082F01AtanSeries.lo) = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082F01AtanSeries.hi) = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082F01AtanShifted.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112c012d732d2635
  have hBridge17 : q11EdgeS000G033082F01AtanShifted.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02e748f47dd9f837
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082F01AtanSeries.lo) = q11EdgeS000G033082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082F01AtanSeries.hi) = q11EdgeS000G033082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf2fea5b7747e21a : q11EdgeS000G033082F01AtanPositive.lo = N3.frac (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d29b5ec8fa27228 : q11EdgeS000G033082F01AtanPositive.hi = N3.frac (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F01AtanPositive_exact : atanP q11EdgeS000G033082F01AtanMagnitude = q11EdgeS000G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082F01AtanMagnitude q11EdgeS000G033082F01AtanReduced q11EdgeS000G033082F01AtanShifted q11EdgeS000G033082F01AtanPositive
    q11EdgeS000G033082F01AtanReduced_exact q11EdgeS000G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01AtanMagnitude = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (4884114397356254593861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4810548622531254593860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082F01AtanShifted.lo = N3.frac (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_112c012d732d2635
  have hBridge24 : q11EdgeS000G033082F01AtanShifted.hi = N3.frac (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02e748f47dd9f837
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (465727066417920378572971013984716453015954948231532634151991006211861324823196457799888017944116004643567712232202639363612703025812799315981447496287602589299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F01AtanShifted.hi) = N3.frac (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (465727066389796545883164469157157896687640212700927036341022384448725034366677568715545841104200518794913172476707182593802517791046515857543255349024269549965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F01AtanShifted.lo) = N3.frac (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082F01AtanPositive.lo = N3.frac (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf2fea5b7747e21a
  have hBridge46 : q11EdgeS000G033082F01AtanPositive.hi = N3.frac (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d29b5ec8fa27228
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F01AtanShifted.hi) = q11EdgeS000G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F01AtanShifted.lo) = q11EdgeS000G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082F01AtanValue_exact : atanI q11EdgeS000G033082F01AtanArgument = q11EdgeS000G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082F01AtanArgument q11EdgeS000G033082F01AtanMagnitude q11EdgeS000G033082F01AtanPositive q11EdgeS000G033082F01AtanValue
    q11EdgeS000G033082F01AtanMagnitude_exact q11EdgeS000G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01AtanArgument = N3.frac (4884114397356254593861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (4884114397356254593861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884114397356254593861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F01AtanPositive.lo = N3.frac (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf2fea5b7747e21a
  have hBridge10 : q11EdgeS000G033082F01AtanPositive.hi = N3.frac (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d29b5ec8fa27228
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710548954288 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 411629494439024921798110286909281091481082784692267726230475252973037013900528737107655374033715782578676944421200573014618482234450583194123662724346558400112748749737951232 rfl
  have hInt13 : (4587859401522299545203561791408582654164363759648459912354992625783373936205821893918185726402911963873044926334652612045763808883094337847825721942540043330297344816790530557 : Int) * 1099511627776 < ((1710548954288 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2537368104214609288896772310962702984750890034587929342615021940544769923280442569386682652142691272598556869309318294957585344187737567407620007780922279999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G033082F01AtanPositive.lo) = N3.frac (1710548954288) 1099511627776 := root129_rdn_cert (1710548954288 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710548954290 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 411629510652335216029294250185248793920343725058334546288004728670587922233893578530213086262882011711264631302185177874399597849784317050838921083657643705878453218101428223 rfl
  have hInt17 : (4587859401524981642909824279785948740517093041672644737922898002056587693390766589614429830138643965586090512850297931696822610668380374442557937072581828680105341428594218499 : Int) * 1099511627776 ≤ (1710548954290 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2537368088001298994665588347686735282311629094221862522557492464847219014947077727964124939913525043465969182428333690097804228572403833550904749421611194694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G033082F01AtanPositive.hi) = N3.frac (1710548954290) 1099511627776 := root129_rup_cert (1710548954290 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082F01AtanValue.lo = N3.frac (106909309643) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G033082F01AtanValue.hi = N3.frac (855274477145) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710548954288 : Int) * 68719476736 = (106909309643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082F01AtanPositive.lo) = q11EdgeS000G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710548954290 : Int) * 549755813888 = (855274477145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082F01AtanPositive.hi) = q11EdgeS000G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082F01 : EV := ⟨⟨((1656047675167 : Rat) / 1099511627776), ((414011918793 : Rat) / 274877906944)⟩, ⟨((187232754673 : Rat) / 137438953472), ((1497862037385 : Rat) / 1099511627776)⟩, ⟨((106909309643 : Rat) / 68719476736), ((855274477145 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082F01AtU_exact : edge q11EdgeS000G033082F01U q11EdgeS000G033082Y = q11EdgeS000G033082F01 := by
  refine q11Edge082_exact q11EdgeS000G033082F01U q11EdgeS000G033082Y q11EdgeS000G033082F01LogArgument q11EdgeS000G033082F01AtanArgument q11EdgeS000G033082F01LogValue q11EdgeS000G033082F01AtanValue q11EdgeS000G033082F01
    q11EdgeS000G033082F01LogArgument_exact q11EdgeS000G033082F01AtanArgument_exact q11EdgeS000G033082F01LogValue_exact q11EdgeS000G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F01U = N3.frac (4884114397356254593861) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (4884114397356254593861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884114397356254593861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082F01LogValue.lo = N3.frac (187232754673) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G033082F01LogValue.hi = N3.frac (1497862037385) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (187232754673 : Int) * (137438953472 : Int) = (187232754673 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) = N3.frac (187232754673) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497862037385 : Int) * (1099511627776 : Int) = (1497862037385 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) = N3.frac (1497862037385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082F01AtanValue.lo = N3.frac (106909309643) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G033082F01AtanValue.hi = N3.frac (855274477145) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((187232754673 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49793801201 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (49793801201) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4884114397356254593861 : Int) * (49793801201 : Int) * (171912161692122977429136343040000 : Int) = (243198621344899261220657629027061 : Int) * 1250825601834534445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (243198621344899261220657629027061) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (106909309643 : Int) * (268612752643942152233025536 : Int) = (24577706874666059804609375 : Int) * 250165120366906889 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.lo) = N3.frac (24577706874666059804609375) (268612752643942152233025536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((243198621344899261220657629027061 : Int) * 268612752643942152233025536 + (24577706874666059804609375 : Int) * 171912161692122977429136343040000) * (171912161692122977429136343040000 : Int) = (258928353744685539495607629027061 : Int) * 171912161692122977429136343040000 * 268612752643942152233025536 := rfl
  have hBridge57 : ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.lo)) = N3.frac (258928353744685539495607629027061) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497862037385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398350409609 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (398350409609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4884114397356254593861 : Int) * (398350409609 : Int) * (1375297293536983819433090744320000 : Int) = (1945588970764078204162617286810349 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (1945588970764078204162617286810349) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (855274477145 : Int) * (2148902021151537217864204288 : Int) = (196621654997558371483203125 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.hi) = N3.frac (196621654997558371483203125) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1945588970764078204162617286810349 : Int) * 2148902021151537217864204288 + (196621654997558371483203125 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (2071426829962515561911867286810349 : Int) * 1375297293536983819433090744320000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.hi)) = N3.frac (2071426829962515561911867286810349) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171912161692122977429136343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1656047675167 : Int) * 171912161692122977429136343040000 ≤ (258928353744685539495607629027061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5489051881026813687585975566336 rfl
  have hInt80 : (258928353744685539495607629027061 : Int) * 1099511627776 < ((1656047675167 : Int)+1) * 171912161692122977429136343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166423109811096163741550367473663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.lo))) = N3.frac (1656047675167) 1099511627776 := root129_rdn_cert (1656047675167 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1656047675172 : Int)-1) * 1375297293536983819433090744320000 < (2071426829962515561911867286810349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74636661834528854317510713933823 rfl
  have hInt84 : (2071426829962515561911867286810349 : Int) * 1099511627776 ≤ (1656047675172 : Int) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1300660631702454965115580030386176 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.hi))) = N3.frac (1656047675172) 1099511627776 := root129_rup_cert (1656047675172 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082F01.g.lo = N3.frac (1656047675167) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1656047675167 : Int) * 1099511627776 = (1656047675167 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.lo))) = q11EdgeS000G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082F01.g.hi = N3.frac (414011918793) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1656047675172 : Int) * 274877906944 = (414011918793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F01AtanValue.hi))) = q11EdgeS000G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082F01.l.lo = N3.frac (187232754673) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187232754673 : Int) * 137438953472 = (187232754673 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.lo) = q11EdgeS000G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082F01.l.hi = N3.frac (1497862037385) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497862037385 : Int) * 1099511627776 = (1497862037385 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F01LogValue.hi) = q11EdgeS000G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082F01.a.lo = N3.frac (106909309643) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106909309643 : Int) * 68719476736 = (106909309643 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G033082F01AtanValue.lo = q11EdgeS000G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082F01.a.hi = N3.frac (855274477145) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855274477145 : Int) * 549755813888 = (855274477145 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082F01AtanValue.hi = q11EdgeS000G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082F01_exact : edge (q11EdgeS000G033082X + frequencyEdge 1) q11EdgeS000G033082Y = q11EdgeS000G033082F01 := by
  rw [q11EdgeS000G033082F01U_exact]
  exact q11EdgeS000G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
