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
def q11EdgeS000G033082F02U : Rat := ((6134939999190789038861 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082F02LogArgument : Rat := ((37642900716896681216575254059627504168177321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082F02AtanArgument : Rat := ((6134939999190789038861 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082F02U_exact : q11EdgeS000G033082X + frequencyEdge 2 = q11EdgeS000G033082F02U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 2 + (5 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (6134939999190789038861 : Int) * 1250825601834534445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G033082X + frequencyEdge 2) = N3.frac (6134939999190789038861) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082F02U = N3.frac (6134939999190789038861) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6134939999190789038861 : Int) * 1250825601834534445000 = (6134939999190789038861 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X + frequencyEdge 2) = q11EdgeS000G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082F02LogArgument_exact : q11EdgeS000G033082F02U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082F02LogArgument := by
  have hBridge1 : q11EdgeS000G033082F02U = N3.frac (6134939999190789038861) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6134939999190789038861 : Int) * (6134939999190789038861 : Int) * (1564564686204725299141100629891458025000000 : Int) = (37637488793671078612794629059627504168177321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082F02U * q11EdgeS000G033082F02U) = N3.frac (37637488793671078612794629059627504168177321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02U ^ 2) = (q11EdgeS000G033082F02U * q11EdgeS000G033082F02U) := pow_two q11EdgeS000G033082F02U
  have hBridge8 : (q11EdgeS000G033082F02U ^ 2) = N3.frac (37637488793671078612794629059627504168177321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37637488793671078612794629059627504168177321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082F02U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082F02LogArgument = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 = (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082F02U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082F02AtanArgument_exact : q11EdgeS000G033082F02U / q11EdgeS000G033082Y = q11EdgeS000G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G033082F02U = N3.frac (6134939999190789038861) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6134939999190789038861 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (6134939999190789038861 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082F02U / q11EdgeS000G033082Y) = N3.frac (6134939999190789038861) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082F02AtanArgument = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6134939999190789038861 : Int) * 73565774825000000000 = (6134939999190789038861 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082F02U / q11EdgeS000G033082Y) = q11EdgeS000G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082F02LogK : Int := 5
def q11EdgeS000G033082F02LogDown : Rat := ((826683761591 : Rat) / 1099511627776)
def q11EdgeS000G033082F02LogUp : Rat := ((103335470199 : Rat) / 137438953472)
def q11EdgeS000G033082F02LogY : Rat := ((-272827866185 : Rat) / 1926195389367)
theorem q11EdgeS000G033082F02LogK_exact : logRed q11EdgeS000G033082F02LogArgument = q11EdgeS000G033082F02LogK := by
  have hBridge1 : q11EdgeS000G033082F02LogArgument = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-710492271835341655513269086644249447402919 : Int) * 37642900716896681216575254059627504168177321 + (17094205362449627606317317833167732733167013 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082F02LogArgument.num = (37642900716896681216575254059627504168177321 : Int) ∧ q11EdgeS000G033082F02LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (-710492271835341655513269086644249447402919) (17094205362449627606317317833167732733167013) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37642900716896681216575254059627504168177321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37642900716896681216575254059627504168177321 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37642900716896681216575254059627504168177321 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37642900716896681216575254059627504168177321 : Int) * 1 * (25033034979275604786257610078263328400000000 : Int) = (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082F02LogArgument / pow2z (4 : Int)) = N3.frac (37642900716896681216575254059627504168177321) (25033034979275604786257610078263328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25033034979275604786257610078263328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25033034979275604786257610078263328399999999 rfl
  have hInt41 : (4 : Int) * 25033034979275604786257610078263328400000000 < (37642900716896681216575254059627504168177321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12796562233587624504695321865829198904531962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37642900716896681216575254059627504168177321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G033082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G033082F02LogDown_exact : rdn (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK) = q11EdgeS000G033082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogArgument = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50066069958551209572515220156526656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37642900716896681216575254059627504168177321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK) = N3.frac (37642900716896681216575254059627504168177321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50066069958551209572515220156526656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826683761591 : Int) * 50066069958551209572515220156526656800000000 ≤ (37642900716896681216575254059627504168177321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32151925638972297004828819485392102916868096 rfl
  have hInt18 : (37642900716896681216575254059627504168177321 : Int) * 1099511627776 < ((826683761591 : Int)+1) * 50066069958551209572515220156526656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17914144319578912567686400671134553883131903 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK)) = N3.frac (826683761591) 1099511627776 := root129_rdn_cert (826683761591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F02LogDown = N3.frac (826683761591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826683761591 : Int) * 1099511627776 = (826683761591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK)) = q11EdgeS000G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F02LogUp_exact : rup (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK) = q11EdgeS000G033082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogArgument = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := rfl
  have hInt10 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50066069958551209572515220156526656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37642900716896681216575254059627504168177321 : Int) * 1 * (50066069958551209572515220156526656800000000 : Int) = (37642900716896681216575254059627504168177321 : Int) * 1564564686204725299141100629891458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK) = N3.frac (37642900716896681216575254059627504168177321) (50066069958551209572515220156526656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50066069958551209572515220156526656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826683761592 : Int)-1) * 50066069958551209572515220156526656800000000 < (37642900716896681216575254059627504168177321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32151925638972297004828819485392102916868095 rfl
  have hInt18 : (37642900716896681216575254059627504168177321 : Int) * 1099511627776 ≤ (826683761592 : Int) * 50066069958551209572515220156526656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17914144319578912567686400671134553883131904 rfl
  have hBridge19 : (rup (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK)) = N3.frac (826683761592) 1099511627776 := root129_rup_cert (826683761592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082F02LogUp = N3.frac (103335470199) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826683761592 : Int) * 137438953472 = (103335470199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082F02LogArgument / pow2z q11EdgeS000G033082F02LogK)) = q11EdgeS000G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082F02LogY_exact : logCoordinate q11EdgeS000G033082F02LogDown = q11EdgeS000G033082F02LogY := by
  have hBridge1 : q11EdgeS000G033082F02LogDown = N3.frac (826683761591) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826683761591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272827866185 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082F02LogDown - (1 : Rat)) = N3.frac (-272827866185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826683761591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926195389367 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082F02LogDown + (1 : Rat)) = N3.frac (1926195389367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272827866185 : Int) * 1099511627776 * (1926195389367 : Int) = (-272827866185 : Int) * 1099511627776 * (1926195389367 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082F02LogDown - (1 : Rat)) / (q11EdgeS000G033082F02LogDown + (1 : Rat))) = N3.frac (-272827866185) (1926195389367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082F02LogDown = ((q11EdgeS000G033082F02LogDown - (1 : Rat)) / (q11EdgeS000G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082F02LogDown = N3.frac (-272827866185) (1926195389367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt23 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272827866185 : Int) * 1926195389367 = (-272827866185 : Int) * 1926195389367 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082F02LogDown = q11EdgeS000G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082F02LogH0 : Rat := ((2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588 : Rat) / 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313)
def q11EdgeS000G033082F02LogH1 : Rat := ((234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299 : Rat) / 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417)
def q11EdgeS000G033082F02LogH2 : Rat := ((189998455124287236455045713061194315389817195173415659195381003379643362528 : Rat) / 936361327428839227327289699257858468201741311213216562969583937379782150765)
def q11EdgeS000G033082F02LogH3 : Rat := ((51275115318680631536144850668855290190192572966877 : Rat) / 353322118975269204207331649763877252246557760837839)
def q11EdgeS000G033082F02LogH4 : Rat := ((1536386328122559944494652 : Rat) / 13604171819401858701089193)
def q11EdgeS000G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F02LogP1 : Rat := ((74435044567060266454225 : Rat) / 3710228678018688736660689)
def q11EdgeS000G033082F02LogP2 : Rat := ((5540575859700248089901269512936654854020350625 : Rat) / 13765796843192306657428505834956256581034717954721)
def q11EdgeS000G033082F02LogP3 : Rat := ((412413011043966216694186383849049465650772462851925745893160012640625 : Rat) / 51074254223391230581488529050428643720094980611629994343795487493442662769)
def q11EdgeS000G033082F02LogP4 : Rat := ((30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625 : Rat) / 189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841)
def q11EdgeS000G033082F02LogP5 : Rat := ((2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625 : Rat) / 703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449)
def q11EdgeS000G033082F02LogP6 : Rat := ((170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625 : Rat) / 2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361)
theorem q11EdgeS000G033082F02LogH6_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 6 0 = q11EdgeS000G033082F02LogH6 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082F02LogH5_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 5 1 = q11EdgeS000G033082F02LogH5 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3710228678018688736660689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH6)) = q11EdgeS000G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 5 0 q11EdgeS000G033082F02LogH6 q11EdgeS000G033082F02LogH5 q11EdgeS000G033082F02LogH6_exact hBridge32
theorem q11EdgeS000G033082F02LogH4_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 4 2 = q11EdgeS000G033082F02LogH4 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH4 = N3.frac (1536386328122559944494652) (13604171819401858701089193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40812515458205576103267579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (1 : Int) * (40812515458205576103267579 : Int) = (74435044567060266454225 : Int) * 3710228678018688736660689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH5) = N3.frac (74435044567060266454225) (40812515458205576103267579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40812515458205576103267579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13604171819401858701089193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40812515458205576103267579 + (74435044567060266454225 : Int) * 9) * (13604171819401858701089193 : Int) = (1536386328122559944494652 : Int) * 9 * 40812515458205576103267579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH5)) = N3.frac (1536386328122559944494652) (13604171819401858701089193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13604171819401858701089193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13604171819401858701089193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1536386328122559944494652 : Int) * 13604171819401858701089193 = (1536386328122559944494652 : Int) * 13604171819401858701089193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH5)) = q11EdgeS000G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 4 1 q11EdgeS000G033082F02LogH5 q11EdgeS000G033082F02LogH4 q11EdgeS000G033082F02LogH5_exact hBridge32
theorem q11EdgeS000G033082F02LogH3_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 3 3 = q11EdgeS000G033082F02LogH3 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH3 = N3.frac (51275115318680631536144850668855290190192572966877) (353322118975269204207331649763877252246557760837839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH4 = N3.frac (1536386328122559944494652) (13604171819401858701089193) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13604171819401858701089193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50474588425038457743904521394839607463793965833977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (1536386328122559944494652 : Int) * (50474588425038457743904521394839607463793965833977 : Int) = (114360984806024827462904182002240389485515304700 : Int) * 3710228678018688736660689 * 13604171819401858701089193 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH4) = N3.frac (114360984806024827462904182002240389485515304700) (50474588425038457743904521394839607463793965833977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50474588425038457743904521394839607463793965833977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353322118975269204207331649763877252246557760837839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50474588425038457743904521394839607463793965833977 + (114360984806024827462904182002240389485515304700 : Int) * 7) * (353322118975269204207331649763877252246557760837839 : Int) = (51275115318680631536144850668855290190192572966877 : Int) * 7 * 50474588425038457743904521394839607463793965833977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH4)) = N3.frac (51275115318680631536144850668855290190192572966877) (353322118975269204207331649763877252246557760837839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353322118975269204207331649763877252246557760837839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353322118975269204207331649763877252246557760837839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51275115318680631536144850668855290190192572966877 : Int) * 353322118975269204207331649763877252246557760837839 = (51275115318680631536144850668855290190192572966877 : Int) * 353322118975269204207331649763877252246557760837839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH4)) = q11EdgeS000G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 3 2 q11EdgeS000G033082F02LogH4 q11EdgeS000G033082F02LogH3 q11EdgeS000G033082F02LogH4_exact hBridge32
theorem q11EdgeS000G033082F02LogH2_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 2 4 = q11EdgeS000G033082F02LogH2 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH2 = N3.frac (189998455124287236455045713061194315389817195173415659195381003379643362528) (936361327428839227327289699257858468201741311213216562969583937379782150765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH3 = N3.frac (51275115318680631536144850668855290190192572966877) (353322118975269204207331649763877252246557760837839) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353322118975269204207331649763877252246557760837839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187272265485767845465457939851571693640348262242643312593916787475956430153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (51275115318680631536144850668855290190192572966877 : Int) * (187272265485767845465457939851571693640348262242643312593916787475956430153 : Int) = (545237927703878197917554641924524349893786586154469320292843180737386475 : Int) * 3710228678018688736660689 * 353322118975269204207331649763877252246557760837839 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH3) = N3.frac (545237927703878197917554641924524349893786586154469320292843180737386475) (187272265485767845465457939851571693640348262242643312593916787475956430153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187272265485767845465457939851571693640348262242643312593916787475956430153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (936361327428839227327289699257858468201741311213216562969583937379782150765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187272265485767845465457939851571693640348262242643312593916787475956430153 + (545237927703878197917554641924524349893786586154469320292843180737386475 : Int) * 5) * (936361327428839227327289699257858468201741311213216562969583937379782150765 : Int) = (189998455124287236455045713061194315389817195173415659195381003379643362528 : Int) * 5 * 187272265485767845465457939851571693640348262242643312593916787475956430153 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH3)) = N3.frac (189998455124287236455045713061194315389817195173415659195381003379643362528) (936361327428839227327289699257858468201741311213216562969583937379782150765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (936361327428839227327289699257858468201741311213216562969583937379782150765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (936361327428839227327289699257858468201741311213216562969583937379782150765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189998455124287236455045713061194315389817195173415659195381003379643362528 : Int) * 936361327428839227327289699257858468201741311213216562969583937379782150765 = (189998455124287236455045713061194315389817195173415659195381003379643362528 : Int) * 936361327428839227327289699257858468201741311213216562969583937379782150765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH3)) = q11EdgeS000G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 2 3 q11EdgeS000G033082F02LogH3 q11EdgeS000G033082F02LogH2 q11EdgeS000G033082F02LogH3_exact hBridge32
theorem q11EdgeS000G033082F02LogH1_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 1 5 = q11EdgeS000G033082F02LogH1 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH1 = N3.frac (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299) (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH2 = N3.frac (189998455124287236455045713061194315389817195173415659195381003379643362528) (936361327428839227327289699257858468201741311213216562969583937379782150765) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (936361327428839227327289699257858468201741311213216562969583937379782150765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (189998455124287236455045713061194315389817195173415659195381003379643362528 : Int) * (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) = (2828508694969784100567832663430772525604916370509680503369580978574145587981806326476123758456160 : Int) * 3710228678018688736660689 * 936361327428839227327289699257858468201741311213216562969583937379782150765 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH2) = N3.frac (2828508694969784100567832663430772525604916370509680503369580978574145587981806326476123758456160) (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 + (2828508694969784100567832663430772525604916370509680503369580978574145587981806326476123758456160 : Int) * 3) * (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) = (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299 : Int) * 3 * 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH2)) = N3.frac (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299) (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299 : Int) * 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 = (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299 : Int) * 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH2)) = q11EdgeS000G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 1 4 q11EdgeS000G033082F02LogH2 q11EdgeS000G033082F02LogH1 q11EdgeS000G033082F02LogH2_exact hBridge32
theorem q11EdgeS000G033082F02LogH0_exact : hsum (q11EdgeS000G033082F02LogY ^ 2) 0 6 = q11EdgeS000G033082F02LogH0 := by
  have hBridge1 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt2 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge6 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge8 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082F02LogH0 = N3.frac (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588) (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082F02LogH1 = N3.frac (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299) (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417) := rfl
  have hInt19 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74435044567060266454225 : Int) * (234436152029244898483810652554370630434660977660587084247212319339570057665859497061587468588241299 : Int) * (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) = (17450265424426960141624792279409719613635611810624365902989408154651744088804345939250968899859397346396479402619438038275 : Int) * 3710228678018688736660689 * 694822930002825343149728459672819573727168183870232211231528215082987736233633072205334034489355417 := rfl
  have hBridge23 : ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH1) = N3.frac (17450265424426960141624792279409719613635611810624365902989408154651744088804345939250968899859397346396479402619438038275) (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 + (17450265424426960141624792279409719613635611810624365902989408154651744088804345939250968899859397346396479402619438038275 : Int) * 1) * (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) = (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588 : Int) * 1 * 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH1)) = N3.frac (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588) (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588 : Int) * 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 = (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588 : Int) * 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082F02LogY ^ 2) * q11EdgeS000G033082F02LogH1)) = q11EdgeS000G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 0 5 q11EdgeS000G033082F02LogH1 q11EdgeS000G033082F02LogH0 q11EdgeS000G033082F02LogH1_exact hBridge32
theorem q11EdgeS000G033082F02LogP0_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F02LogP0 := by
  have hBridge1 : q11EdgeS000G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082F02LogP1_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F02LogP1 := by
  have hBridge1 : q11EdgeS000G033082F02LogP1 = N3.frac (74435044567060266454225) (3710228678018688736660689) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74435044567060266454225 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP0 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74435044567060266454225 : Int) * 3710228678018688736660689 = (74435044567060266454225 : Int) * 3710228678018688736660689 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP0 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 0 q11EdgeS000G033082F02LogP0 q11EdgeS000G033082F02LogP1 q11EdgeS000G033082F02LogP0_exact hBridge19
theorem q11EdgeS000G033082F02LogP2_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F02LogP2 := by
  have hBridge1 : q11EdgeS000G033082F02LogP2 = N3.frac (5540575859700248089901269512936654854020350625) (13765796843192306657428505834956256581034717954721) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP1 = N3.frac (74435044567060266454225) (3710228678018688736660689) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13765796843192306657428505834956256581034717954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74435044567060266454225 : Int) * (74435044567060266454225 : Int) * (13765796843192306657428505834956256581034717954721 : Int) = (5540575859700248089901269512936654854020350625 : Int) * 3710228678018688736660689 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP1 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (5540575859700248089901269512936654854020350625) (13765796843192306657428505834956256581034717954721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13765796843192306657428505834956256581034717954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13765796843192306657428505834956256581034717954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5540575859700248089901269512936654854020350625 : Int) * 13765796843192306657428505834956256581034717954721 = (5540575859700248089901269512936654854020350625 : Int) * 13765796843192306657428505834956256581034717954721 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP1 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 1 q11EdgeS000G033082F02LogP1 q11EdgeS000G033082F02LogP2 q11EdgeS000G033082F02LogP1_exact hBridge19
theorem q11EdgeS000G033082F02LogP3_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F02LogP3 := by
  have hBridge1 : q11EdgeS000G033082F02LogP3 = N3.frac (412413011043966216694186383849049465650772462851925745893160012640625) (51074254223391230581488529050428643720094980611629994343795487493442662769) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP2 = N3.frac (5540575859700248089901269512936654854020350625) (13765796843192306657428505834956256581034717954721) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (13765796843192306657428505834956256581034717954721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51074254223391230581488529050428643720094980611629994343795487493442662769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5540575859700248089901269512936654854020350625 : Int) * (74435044567060266454225 : Int) * (51074254223391230581488529050428643720094980611629994343795487493442662769 : Int) = (412413011043966216694186383849049465650772462851925745893160012640625 : Int) * 13765796843192306657428505834956256581034717954721 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP2 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (412413011043966216694186383849049465650772462851925745893160012640625) (51074254223391230581488529050428643720094980611629994343795487493442662769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51074254223391230581488529050428643720094980611629994343795487493442662769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51074254223391230581488529050428643720094980611629994343795487493442662769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412413011043966216694186383849049465650772462851925745893160012640625 : Int) * 51074254223391230581488529050428643720094980611629994343795487493442662769 = (412413011043966216694186383849049465650772462851925745893160012640625 : Int) * 51074254223391230581488529050428643720094980611629994343795487493442662769 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP2 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 2 q11EdgeS000G033082F02LogP2 q11EdgeS000G033082F02LogP3 q11EdgeS000G033082F02LogP2_exact hBridge19
theorem q11EdgeS000G033082F02LogP4_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F02LogP4 := by
  have hBridge1 : q11EdgeS000G033082F02LogP4 = N3.frac (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625) (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP3 = N3.frac (412413011043966216694186383849049465650772462851925745893160012640625) (51074254223391230581488529050428643720094980611629994343795487493442662769) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (51074254223391230581488529050428643720094980611629994343795487493442662769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412413011043966216694186383849049465650772462851925745893160012640625 : Int) * (74435044567060266454225 : Int) * (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 : Int) = (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625 : Int) * 51074254223391230581488529050428643720094980611629994343795487493442662769 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP3 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625) (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625 : Int) * 189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 = (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625 : Int) * 189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP3 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 3 q11EdgeS000G033082F02LogP3 q11EdgeS000G033082F02LogP4 q11EdgeS000G033082F02LogP3_exact hBridge19
theorem q11EdgeS000G033082F02LogP5_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F02LogP5 := by
  have hBridge1 : q11EdgeS000G033082F02LogP5 = N3.frac (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625) (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP4 = N3.frac (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625) (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30697980857093143205926018501069412590828640949290847805800438857285174339376781647937890625 : Int) * (74435044567060266454225 : Int) * (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 : Int) = (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625 : Int) * 189497162728043275404471398092587156471045868328245148517689513204451200790990837874182009406187841 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP4 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625) (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625 : Int) * 703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 = (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625 : Int) * 703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP4 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 4 q11EdgeS000G033082F02LogP4 q11EdgeS000G033082F02LogP5 q11EdgeS000G033082F02LogP4_exact hBridge19
theorem q11EdgeS000G033082F02LogP6_exact : (q11EdgeS000G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F02LogP6 := by
  have hBridge1 : q11EdgeS000G033082F02LogP6 = N3.frac (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625) (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361) := rfl
  have hBridge2 : q11EdgeS000G033082F02LogP5 = N3.frac (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625) (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449) := rfl
  have hBridge3 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hInt4 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge8 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge10 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge9.trans hBridge8
  have hInt11 : (703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2285005573216491031061340375813549573501572027387958256414559224875680218417753013236379787746059753325994619140625 : Int) * (74435044567060266454225 : Int) * (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 : Int) = (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625 : Int) * 703077807556760337802893962150109009915555725783538451143476980814862371997520760022040125437352212807101396939423814482449 * 3710228678018688736660689 := rfl
  have hBridge15 : (q11EdgeS000G033082F02LogP5 * (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625) (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625 : Int) * 2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 = (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625 : Int) * 2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 := rfl
  have hBridge19 : (q11EdgeS000G033082F02LogP5 * (q11EdgeS000G033082F02LogY ^ 2)) = q11EdgeS000G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02LogY ^ 2) 5 q11EdgeS000G033082F02LogP5 q11EdgeS000G033082F02LogP6 q11EdgeS000G033082F02LogP5_exact hBridge19
def q11EdgeS000G033082F02LogPositive : QI := ⟨((1748518567921 : Rat) / 549755813888), ((1748518567943 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082F02LogPositive_exact : logPos q11EdgeS000G033082F02LogArgument q11EdgeS000G033082F02LogK = q11EdgeS000G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082F02LogArgument q11EdgeS000G033082F02LogK q11EdgeS000G033082F02LogDown q11EdgeS000G033082F02LogUp q11EdgeS000G033082F02LogY q11EdgeS000G033082F02LogH0 q11EdgeS000G033082F02LogP6 q11EdgeS000G033082F02LogPositive
    q11EdgeS000G033082F02LogDown_exact q11EdgeS000G033082F02LogUp_exact q11EdgeS000G033082F02LogY_exact q11EdgeS000G033082F02LogH0_exact q11EdgeS000G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02LogDown = N3.frac (826683761591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082F02LogUp = N3.frac (103335470199) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G033082F02LogY = N3.frac (-272827866185) (1926195389367) := rfl
  have hBridge7 : q11EdgeS000G033082F02LogH0 = N3.frac (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588) (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313) := rfl
  have hBridge8 : q11EdgeS000G033082F02LogP6 = N3.frac (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625) (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826683761591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826683761590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926195389367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926195389366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272827866185 : Int) * 1 < (0 : Int) * 1926195389367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272827866184 rfl
  have hBridge16 : q11EdgeS000G033082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082F02LogY) = N3.frac (272827866185) (1926195389367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272827866185) (1926195389367))
  have hInt18 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272827866185 : Int) * (2595402226465881532085569320163142755970673273016932020095738337809147108079713799353398095503484177639101601513840091140588 : Int) * (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) = (-708098051338484592103904490451011334195018957515019500417921830116568313272151888763086835125058431418185580961437157811192546886216780 : Int) * 1926195389367 * 2577951961041454571943944527883733036357037661206307654192748929654495363990909453414147126603624780292705122111220653102313 := rfl
  have hBridge22 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0) = N3.frac (-708098051338484592103904490451011334195018957515019500417921830116568313272151888763086835125058431418185580961437157811192546886216780) (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-708098051338484592103904490451011334195018957515019500417921830116568313272151888763086835125058431418185580961437157811192546886216780 : Int) * (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) = (-1416196102676969184207808980902022668390037915030039000835843660233136626544303777526173670250116862836371161922874315622385093772433560 : Int) * 1 * 4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) = N3.frac (-1416196102676969184207808980902022668390037915030039000835843660233136626544303777526173670250116862836371161922874315622385093772433560) (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5024633698746425032106727847081328526144188047262386815099268130489496840194534982805203090822815692755091922820000640775551784471623322617222666012782678710487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272827866185 : Int) * (170084491678350600620188773727176672708979467685689418178907446363858650938515261427447481920515524319048349081382548961451409785400390625 : Int) * (5024633698746425032106727847081328526144188047262386815099268130489496840194534982805203090822815692755091922820000640775551784471623322617222666012782678710487 : Int) = (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 1926195389367 * 2608579444475596954086667562327718525532154800725714956652785727023627756372364359458315249295622727847573713457758198348877121975908446561058747361 := rfl
  have hBridge32 : ((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) = N3.frac (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625) (5024633698746425032106727847081328526144188047262386815099268130489496840194534982805203090822815692755091922820000640775551784471623322617222666012782678710487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926195389367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272827866185 : Int) * (-272827866185 : Int) * (3710228678018688736660689 : Int) = (74435044567060266454225 : Int) * 1926195389367 * 1926195389367 := rfl
  have hBridge37 : (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) = N3.frac (74435044567060266454225) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082F02LogY ^ 2) = (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogY) := pow_two q11EdgeS000G033082F02LogY
  have hBridge39 : (q11EdgeS000G033082F02LogY ^ 2) = N3.frac (74435044567060266454225) (3710228678018688736660689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3710228678018688736660689 - (74435044567060266454225 : Int) * 1) * (3710228678018688736660689 : Int) = (3635793633451628470206464 : Int) * 1 * 3710228678018688736660689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2)) = N3.frac (3635793633451628470206464) (3710228678018688736660689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5024633698746425032106727847081328526144188047262386815099268130489496840194534982805203090822815692755091922820000640775551784471623322617222666012782678710487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3710228678018688736660689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4923828905900322433487884583106396170823330661821010595303184371736527464347123585427429088026084540326443251336054651449242826332558872932414909710888507277312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3635793633451628470206464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 3710228678018688736660689 * (4923828905900322433487884583106396170823330661821010595303184371736527464347123585427429088026084540326443251336054651449242826332558872932414909710888507277312 : Int) = (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 5024633698746425032106727847081328526144188047262386815099268130489496840194534982805203090822815692755091922820000640775551784471623322617222666012782678710487 * (3635793633451628470206464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))) = N3.frac (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625) (4923828905900322433487884583106396170823330661821010595303184371736527464347123585427429088026084540326443251336054651449242826332558872932414909710888507277312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4923828905900322433487884583106396170823330661821010595303184371736527464347123585427429088026084540326443251336054651449242826332558872932414909710888507277312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * (2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 : Int) = (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 1 * 4923828905900322433487884583106396170823330661821010595303184371736527464347123585427429088026084540326443251336054651449242826332558872932414909710888507277312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2)))) = N3.frac (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625) (2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G033082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G033082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G033082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((103335470199 : Int) * 1099511627776 - (826683761591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826683761591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826683761591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826683761591 : Int) = (1 : Int) * 1099511627776 * (826683761591 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) / q11EdgeS000G033082F02LogDown) = N3.frac (1) (826683761591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1416196102676969184207808980902022668390037915030039000835843660233136626544303777526173670250116862836371161922874315622385093772433560 : Int) * 2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 - (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871) * (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) = (-7723495161258341620859880697034428616895887915293803205225495892649694450988259966465162046285125883787163741150219953495574678602341468548570430061053897469635 : Int) * 4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 * 2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) = N3.frac (-7723495161258341620859880697034428616895887915293803205225495892649694450988259966465162046285125883787163741150219953495574678602341468548570430061053897469635) (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7723495161258341620859880697034428616895887915293803205225495892649694450988259966465162046285125883787163741150219953495574678602341468548570430061053897469635 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) * (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Int) = (8214216541296176831408865679588909970806069285573222658985643598834817748806129130874685404288965918915801412646937360401152685602805034537588551924899493808882382873769036461 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogK : Rat) * L2.lo)) = N3.frac (8214216541296176831408865679588909970806069285573222658985643598834817748806129130874685404288965918915801412646937360401152685602805034537588551924899493808882382873769036461) (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1416196102676969184207808980902022668390037915030039000835843660233136626544303777526173670250116862836371161922874315622385093772433560 : Int) * 2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 + (46403788935764783727519240767877400959698991657663804222385467166058892838507866407307933683525616275132436229720605742849075952310817340084228515625 : Int) * 4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871) * (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) = (-7723495160237458264273055455029005320002585094180425388756892199757214173334964324017988985324351342749600183097306356441721352259661797597732448579200870125885 : Int) * 4965639181367665804033608543984856144471225325057966802884194414623913190424366225667504272034493277949476970914737946982061825523305871 * 2461914452950161216743942291553198085411665330910505297651592185868263732173561792713714544013042270163221625668027325724621413166279436466207454855444253638656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) = N3.frac (-7723495160237458264273055455029005320002585094180425388756892199757214173334964324017988985324351342749600183097306356441721352259661797597732448579200870125885) (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826683761591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7723495160237458264273055455029005320002585094180425388756892199757214173334964324017988985324351342749600183097306356441721352259661797597732448579200870125885 : Int) * 826683761591 + (1 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) * (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) = (-7723495160204699596157532377120245931461737271343020874477205640951237146540290806512838511134370332903847705381760999851051616292893458491009647731713185288509 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 * 826683761591 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) / q11EdgeS000G033082F02LogDown)) = N3.frac (-7723495160204699596157532377120245931461737271343020874477205640951237146540290806512838511134370332903847705381760999851051616292893458491009647731713185288509) (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7723495160204699596157532377120245931461737271343020874477205640951237146540290806512838511134370332903847705381760999851051616292893458491009647731713185288509 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216) * (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Int) = (8214216541396659965186269855807557122024013189494942040837405592710181584695831615975915838746773598042786040913193337889050582533613055412795972279121417750186342721891579219 : Int) * 27081058982451773384183365207085178939528318640015558274167514044550901053909179719850859984143464971795437882348300582970835544829073801128282003409886790025216 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) / q11EdgeS000G033082F02LogDown)) + ((q11EdgeS000G033082F02LogK : Rat) * L2.hi)) = N3.frac (8214216541396659965186269855807557122024013189494942040837405592710181584695831615975915838746773598042786040913193337889050582533613055412795972279121417750186342721891579219) (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497037135842 : Int) * 2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 ≤ (8214216541296176831408865679588909970806069285573222658985643598834817748806129130874685404288965918915801412646937360401152685602805034537588551924899493808882382873769036461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427761822513191179978567227771185339166586665970936230629492770989578104490156308680040670706817297357792335477952126521680179081716177453968758863774093667458011501204340736 rfl
  have hInt115 : (8214216541296176831408865679588909970806069285573222658985643598834817748806129130874685404288965918915801412646937360401152685602805034537588551924899493808882382873769036461 : Int) * 1099511627776 < ((3497037135842 : Int)+1) * 2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154889218751511939698343669205779510260476192612090490768623726484224562546775656180003807151102869782733280438137940671430815717809445975165801092765707932541988498795659263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogK : Rat) * L2.lo))) = N3.frac (3497037135842) 1099511627776 := root129_rdn_cert (3497037135842 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497037135886 : Int)-1) * 2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 < (8214216541396659965186269855807557122024013189494942040837405592710181584695831615975915838746773598042786040913193337889050582533613055412795972279121417750186342721891579219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856141031758190475896476377988419554628711367420130230143117042946172011908344950873929392079817341876561391894707232097708878158413285305604787382144997471220736869944786943 rfl
  have hInt119 : (8214216541396659965186269855807557122024013189494942040837405592710181584695831615975915838746773598042786040913193337889050582533613055412795972279121417750186342721891579219 : Int) * 1099511627776 ≤ (3497037135886 : Int) * 2582651041264703119676910896976964849427062858583026721398116497473802667036931964860044477857920167140525615916090067193110994799525623429134559956539801600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1726510009506512643780434518988545294798351491162896491254999454527630655128587013986115085778102825263964224021382835095402116641112338123529772574394804128779263130055213056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) / q11EdgeS000G033082F02LogDown)) + ((q11EdgeS000G033082F02LogK : Rat) * L2.hi))) = N3.frac (3497037135886) 1099511627776 := root129_rup_cert (3497037135886 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082F02LogPositive.lo = N3.frac (1748518567921) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G033082F02LogPositive.hi = N3.frac (1748518567943) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497037135842 : Int) * 549755813888 = (1748518567921 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogK : Rat) * L2.lo))) = q11EdgeS000G033082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497037135886 : Int) * 549755813888 = (1748518567943 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082F02LogY * q11EdgeS000G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082F02LogY) * q11EdgeS000G033082F02LogP6) / ((1 : Rat) - (q11EdgeS000G033082F02LogY ^ 2))))) + ((q11EdgeS000G033082F02LogUp - q11EdgeS000G033082F02LogDown) / q11EdgeS000G033082F02LogDown)) + ((q11EdgeS000G033082F02LogK : Rat) * L2.hi))) = q11EdgeS000G033082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082F02LogValue : QI := ⟨((1748518567921 : Rat) / 549755813888), ((1748518567943 : Rat) / 549755813888)⟩
theorem q11EdgeS000G033082F02LogValue_exact : logI q11EdgeS000G033082F02LogArgument = q11EdgeS000G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082F02LogArgument q11EdgeS000G033082F02LogK q11EdgeS000G033082F02LogPositive q11EdgeS000G033082F02LogValue q11EdgeS000G033082F02LogK_exact q11EdgeS000G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02LogArgument = N3.frac (37642900716896681216575254059627504168177321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (37642900716896681216575254059627504168177321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37642900716896681216575254059627504168177320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F02LogPositive.lo = N3.frac (1748518567921) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082F02LogPositive.hi = N3.frac (1748518567943) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G033082F02LogValue.lo = N3.frac (1748518567921) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082F02LogValue.hi = N3.frac (1748518567943) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748518567921 : Int) * 549755813888 = (1748518567921 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082F02LogPositive.lo = q11EdgeS000G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748518567943 : Int) * 549755813888 = (1748518567943 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G033082F02LogPositive.hi = q11EdgeS000G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082F02AtanMagnitude : Rat := ((6134939999190789038861 : Rat) / 73565774825000000000)
def q11EdgeS000G033082F02AtanReduced : Rat := ((73565774825000000000 : Rat) / 6134939999190789038861)
def q11EdgeS000G033082F02AtanRatio : Rat := ((73565774825000000000 : Rat) / 6134939999190789038861)
def q11EdgeS000G033082F02AtanDown : Rat := ((6592275135 : Rat) / 549755813888)
def q11EdgeS000G033082F02AtanUp : Rat := ((13184550271 : Rat) / 1099511627776)
def q11EdgeS000G033082F02AtanIndex : Nat := 0
theorem q11EdgeS000G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082F02AtanArgument = q11EdgeS000G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082F02AtanArgument = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (6134939999190789038861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6134939999190789038861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082F02AtanMagnitude = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6134939999190789038861 : Int) * 73565774825000000000 = (6134939999190789038861 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082F02AtanArgument = q11EdgeS000G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082F02AtanMagnitude = q11EdgeS000G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G033082F02AtanMagnitude = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (6134939999190789038861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6061374224365789038860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (6134939999190789038861 : Int) = (73565774825000000000 : Int) * 1 * (6134939999190789038861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082F02AtanMagnitude) = N3.frac (73565774825000000000) (6134939999190789038861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082F02AtanReduced = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hInt14 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 6134939999190789038861 = (73565774825000000000 : Int) * 6134939999190789038861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082F02AtanMagnitude) = q11EdgeS000G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082F02AtanIndex_exact : atIdx q11EdgeS000G033082F02AtanReduced = q11EdgeS000G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G033082F02AtanReduced = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6134939999190789038861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6134939999190789038860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73565774825000000000 : Int) * 8 < (1 : Int) * 6134939999190789038861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5546413800590789038860 rfl
  have hBridge13 : q11EdgeS000G033082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082F02AtanIndex]
theorem q11EdgeS000G033082F02AtanRatio_exact : (q11EdgeS000G033082F02AtanReduced - (q11EdgeS000G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082F02AtanReduced * ((q11EdgeS000G033082F02AtanIndex : Rat) / 4)) = q11EdgeS000G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G033082F02AtanReduced = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 1 - (0 : Int) * 6134939999190789038861) * (6134939999190789038861 : Int) = (73565774825000000000 : Int) * 6134939999190789038861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082F02AtanReduced - ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (73565774825000000000) (6134939999190789038861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6134939999190789038861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082F02AtanReduced * ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082F02AtanReduced * ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73565774825000000000 : Int) * 1 * (6134939999190789038861 : Int) = (73565774825000000000 : Int) * 6134939999190789038861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F02AtanReduced - ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F02AtanReduced * ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73565774825000000000) (6134939999190789038861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082F02AtanRatio = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hInt35 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6134939999190789038861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73565774825000000000 : Int) * 6134939999190789038861 = (73565774825000000000 : Int) * 6134939999190789038861 := rfl
  have hBridge38 : ((q11EdgeS000G033082F02AtanReduced - ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082F02AtanReduced * ((q11EdgeS000G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082F02AtanDown_exact : rdn q11EdgeS000G033082F02AtanRatio = q11EdgeS000G033082F02AtanDown := by
  have hBridge1 : q11EdgeS000G033082F02AtanRatio = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hInt2 : 0 < (6134939999190789038861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13184550270 : Int) * 6134939999190789038861 ≤ (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3673714135372161957530 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 < ((13184550270 : Int)+1) * 6134939999190789038861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461225863818627081330 rfl
  have hBridge5 : (rdn q11EdgeS000G033082F02AtanRatio) = N3.frac (13184550270) 1099511627776 := root129_rdn_cert (13184550270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13184550270 : Int) * 549755813888 = (6592275135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082F02AtanRatio) = q11EdgeS000G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082F02AtanUp_exact : rup q11EdgeS000G033082F02AtanRatio = q11EdgeS000G033082F02AtanUp := by
  have hBridge1 : q11EdgeS000G033082F02AtanRatio = N3.frac (73565774825000000000) (6134939999190789038861) := rfl
  have hInt2 : 0 < (6134939999190789038861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13184550271 : Int)-1) * 6134939999190789038861 < (73565774825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3673714135372161957529 rfl
  have hInt4 : (73565774825000000000 : Int) * 1099511627776 ≤ (13184550271 : Int) * 6134939999190789038861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461225863818627081331 rfl
  have hBridge5 : (rup q11EdgeS000G033082F02AtanRatio) = N3.frac (13184550271) 1099511627776 := root129_rup_cert (13184550271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082F02AtanUp = N3.frac (13184550271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13184550271 : Int) * 1099511627776 = (13184550271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082F02AtanRatio) = q11EdgeS000G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082F02AtanH0 : Rat := ((194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G033082F02AtanH1 : Rat := ((642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G033082F02AtanH2 : Rat := ((2125519569604134882114656539156580812146904624823734079810846700407763293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G033082F02AtanH3 : Rat := ((1004670016777456671975126563208043850840945054471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G033082F02AtanH4 : Rat := ((3324154881117130377027959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082F02AtanP1 : Rat := ((43458091455539268225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082F02AtanP2 : Rat := ((1888605712958015152706941844968494650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082F02AtanP3 : Rat := ((82075199797183366132165797842930648594453908200539538890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082F02AtanP4 : Rat := ((3566831539017652724087558293734740017048711188026851665371928393289240812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082F02AtanP5 : Rat := ((155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082F02AtanP6 : Rat := ((6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082F02AtanH6_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 6 0 = q11EdgeS000G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082F02AtanH5_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 5 1 = q11EdgeS000G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-43458091455539268225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH6)) = q11EdgeS000G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 5 0 q11EdgeS000G033082F02AtanH6 q11EdgeS000G033082F02AtanH5 q11EdgeS000G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f36965a1b87426d8 : q11EdgeS000G033082F02AtanH4 = N3.frac (3324154881117130377027959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanH4_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 4 2 = q11EdgeS000G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH4 = N3.frac (3324154881117130377027959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f36965a1b87426d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43458091455539268225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-43458091455539268225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH5) = N3.frac (-43458091455539268225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-43458091455539268225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324154881117130377027959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH5)) = N3.frac (3324154881117130377027959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324154881117130377027959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324154881117130377027959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH5)) = q11EdgeS000G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 4 1 q11EdgeS000G033082F02AtanH5 q11EdgeS000G033082F02AtanH4 q11EdgeS000G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90cee0fb02c50d7b : q11EdgeS000G033082F02AtanH3 = N3.frac (1004670016777456671975126563208043850840945054471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanH3_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 3 3 = q11EdgeS000G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH3 = N3.frac (1004670016777456671975126563208043850840945054471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90cee0fb02c50d7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH4 = N3.frac (3324154881117130377027959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f36965a1b87426d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43458091455539268225 : Int) * (3324154881117130377027959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-16051269648440612843822754914389310358366975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH4) = N3.frac (-16051269648440612843822754914389310358366975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-16051269648440612843822754914389310358366975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004670016777456671975126563208043850840945054471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH4)) = N3.frac (1004670016777456671975126563208043850840945054471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004670016777456671975126563208043850840945054471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004670016777456671975126563208043850840945054471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH4)) = q11EdgeS000G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 3 2 q11EdgeS000G033082F02AtanH4 q11EdgeS000G033082F02AtanH3 q11EdgeS000G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec1a6ed7bed5c5ad : q11EdgeS000G033082F02AtanH2 = N3.frac (2125519569604134882114656539156580812146904624823734079810846700407763293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanH2_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 2 4 = q11EdgeS000G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH2 = N3.frac (2125519569604134882114656539156580812146904624823734079810846700407763293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec1a6ed7bed5c5ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH3 = N3.frac (1004670016777456671975126563208043850840945054471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90cee0fb02c50d7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-43458091455539268225 : Int) * (1004670016777456671975126563208043850840945054471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-43661041471752883049653284948605441607387720948995835842152104483975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH3) = N3.frac (-43661041471752883049653284948605441607387720948995835842152104483975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-43661041471752883049653284948605441607387720948995835842152104483975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125519569604134882114656539156580812146904624823734079810846700407763293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH3)) = N3.frac (2125519569604134882114656539156580812146904624823734079810846700407763293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125519569604134882114656539156580812146904624823734079810846700407763293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125519569604134882114656539156580812146904624823734079810846700407763293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH3)) = q11EdgeS000G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 2 3 q11EdgeS000G033082F02AtanH3 q11EdgeS000G033082F02AtanH2 q11EdgeS000G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d55b5a3322faefdf : q11EdgeS000G033082F02AtanH1 = N3.frac (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanH1_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 1 5 = q11EdgeS000G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH1 = N3.frac (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d55b5a3322faefdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH2 = N3.frac (2125519569604134882114656539156580812146904624823734079810846700407763293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec1a6ed7bed5c5ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-43458091455539268225 : Int) * (2125519569604134882114656539156580812146904624823734079810846700407763293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-18474204769278991403719514689023806515546793682477563718258606204479433323012392520447252985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH2) = N3.frac (-18474204769278991403719514689023806515546793682477563718258606204479433323012392520447252985) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-18474204769278991403719514689023806515546793682477563718258606204479433323012392520447252985 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH2)) = N3.frac (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH2)) = q11EdgeS000G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 1 4 q11EdgeS000G033082F02AtanH2 q11EdgeS000G033082F02AtanH1 q11EdgeS000G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6849051e7fc3a68d : q11EdgeS000G033082F02AtanH0 = N3.frac (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanH0_exact : hsum (-q11EdgeS000G033082F02AtanDown ^ 2) 0 6 = q11EdgeS000G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge8 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (-43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082F02AtanH0 = N3.frac (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6849051e7fc3a68d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082F02AtanH1 = N3.frac (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d55b5a3322faefdf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-43458091455539268225 : Int) * (642409428033778398746166464014743525550798079234039533269478832784163588594989253259032723452437 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-9305962558464204491297800146980626005453156430148415804477492044668964601890875209801483666377601510206315524304775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH1) = N3.frac (-9305962558464204491297800146980626005453156430148415804477492044668964601890875209801483666377601510206315524304775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-9305962558464204491297800146980626005453156430148415804477492044668964601890875209801483666377601510206315524304775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH1)) = N3.frac (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082F02AtanDown ^ 2)) * q11EdgeS000G033082F02AtanH1)) = q11EdgeS000G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082F02AtanDown ^ 2) 0 5 q11EdgeS000G033082F02AtanH1 q11EdgeS000G033082F02AtanH0 q11EdgeS000G033082F02AtanH1_exact hBridge33
theorem q11EdgeS000G033082F02AtanP0_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31ec3de61a7594dc : q11EdgeS000G033082F02AtanP1 = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP1_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP1 = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31ec3de61a7594dc
  have hBridge2 : q11EdgeS000G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP0 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43458091455539268225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (43458091455539268225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP0 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 0 q11EdgeS000G033082F02AtanP0 q11EdgeS000G033082F02AtanP1 q11EdgeS000G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0e6fc125f3d1dd6 : q11EdgeS000G033082F02AtanP2 = N3.frac (1888605712958015152706941844968494650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP2_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP2 = N3.frac (1888605712958015152706941844968494650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0e6fc125f3d1dd6
  have hBridge2 : q11EdgeS000G033082F02AtanP1 = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31ec3de61a7594dc
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43458091455539268225 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1888605712958015152706941844968494650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP1 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (1888605712958015152706941844968494650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1888605712958015152706941844968494650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1888605712958015152706941844968494650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP1 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 1 q11EdgeS000G033082F02AtanP1 q11EdgeS000G033082F02AtanP2 q11EdgeS000G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d47b05086867519a : q11EdgeS000G033082F02AtanP3 = N3.frac (82075199797183366132165797842930648594453908200539538890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP3_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP3 = N3.frac (82075199797183366132165797842930648594453908200539538890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d47b05086867519a
  have hBridge2 : q11EdgeS000G033082F02AtanP2 = N3.frac (1888605712958015152706941844968494650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0e6fc125f3d1dd6
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1888605712958015152706941844968494650625 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (82075199797183366132165797842930648594453908200539538890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP2 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (82075199797183366132165797842930648594453908200539538890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82075199797183366132165797842930648594453908200539538890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (82075199797183366132165797842930648594453908200539538890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP2 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 2 q11EdgeS000G033082F02AtanP2 q11EdgeS000G033082F02AtanP3 q11EdgeS000G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54e6580a02b359f8 : q11EdgeS000G033082F02AtanP4 = N3.frac (3566831539017652724087558293734740017048711188026851665371928393289240812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP4_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP4 = N3.frac (3566831539017652724087558293734740017048711188026851665371928393289240812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54e6580a02b359f8
  have hBridge2 : q11EdgeS000G033082F02AtanP3 = N3.frac (82075199797183366132165797842930648594453908200539538890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d47b05086867519a
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82075199797183366132165797842930648594453908200539538890625 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3566831539017652724087558293734740017048711188026851665371928393289240812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP3 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (3566831539017652724087558293734740017048711188026851665371928393289240812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3566831539017652724087558293734740017048711188026851665371928393289240812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3566831539017652724087558293734740017048711188026851665371928393289240812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP3 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 3 q11EdgeS000G033082F02AtanP3 q11EdgeS000G033082F02AtanP4 q11EdgeS000G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15e47153d49e750d : q11EdgeS000G033082F02AtanP5 = N3.frac (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP5_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP5 = N3.frac (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_15e47153d49e750d
  have hBridge2 : q11EdgeS000G033082F02AtanP4 = N3.frac (3566831539017652724087558293734740017048711188026851665371928393289240812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54e6580a02b359f8
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3566831539017652724087558293734740017048711188026851665371928393289240812890625 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP4 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP4 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 4 q11EdgeS000G033082F02AtanP4 q11EdgeS000G033082F02AtanP5 q11EdgeS000G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d383dc651a923d89 : q11EdgeS000G033082F02AtanP6 = N3.frac (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanP6_exact : (q11EdgeS000G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G033082F02AtanP6 = N3.frac (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d383dc651a923d89
  have hBridge2 : q11EdgeS000G033082F02AtanP5 = N3.frac (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_15e47153d49e750d
  have hBridge3 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6592275135 : Int) * (6592275135 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (43458091455539268225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082F02AtanDown ^ 2) = (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanDown) := pow_two q11EdgeS000G033082F02AtanDown
  have hBridge10 : (q11EdgeS000G033082F02AtanDown ^ 2) = N3.frac (43458091455539268225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155007691229131031855747057584953197477197511868982948890357202255198449303595514966874459462890625 : Int) * (43458091455539268225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082F02AtanP5 * (q11EdgeS000G033082F02AtanDown ^ 2)) = N3.frac (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082F02AtanP5 * (q11EdgeS000G033082F02AtanDown ^ 2)) = q11EdgeS000G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082F02AtanDown ^ 2) 5 q11EdgeS000G033082F02AtanP5 q11EdgeS000G033082F02AtanP6 q11EdgeS000G033082F02AtanP5_exact hBridge19
def q11EdgeS000G033082F02AtanSeries : QI := ⟨((5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Rat) / (1001 * 2 ^ 507)), ((5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G033082F02AtanShifted : QI := ⟨((5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Rat) / (1001 * 2 ^ 507)), ((5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G033082F02AtanPositive : QI := ⟨((62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G033082F02AtanValue : QI := ⟨((107120306737 : Rat) / 68719476736), ((856962453897 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5fb0b1f87588b0e2 : q11EdgeS000G033082F02AtanSeries.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68bdbad8bc503136 : q11EdgeS000G033082F02AtanSeries.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanSeries_exact : atser q11EdgeS000G033082F02AtanRatio = q11EdgeS000G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082F02AtanRatio q11EdgeS000G033082F02AtanDown q11EdgeS000G033082F02AtanUp q11EdgeS000G033082F02AtanH0 q11EdgeS000G033082F02AtanP6 q11EdgeS000G033082F02AtanSeries
    q11EdgeS000G033082F02AtanDown_exact q11EdgeS000G033082F02AtanUp_exact q11EdgeS000G033082F02AtanH0_exact q11EdgeS000G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02AtanDown = N3.frac (6592275135) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082F02AtanUp = N3.frac (13184550271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082F02AtanH0 = N3.frac (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6849051e7fc3a68d
  have hBridge7 : q11EdgeS000G033082F02AtanP6 = N3.frac (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d383dc651a923d89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6592275135 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6592275135 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (6592275135 : Int) * (194163780573273529353619811813360748205427501968423572763844712404078247925336363017839702620406486676384856420707684473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (1279981062790787133111560507660597321179635593271602273878956724582631106392560242433838233000300025709440680672776367454783478855 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) = N3.frac (1279981062790787133111560507660597321179635593271602273878956724582631106392560242433838233000300025709440680672776367454783478855) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6592275135 : Int) * (6736338421747568465076055555715314659651535245412311750912736930627715107085961814536953994316138283464496855712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) = N3.frac (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat)) = N3.frac (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1279981062790787133111560507660597321179635593271602273878956724582631106392560242433838233000300025709440680672776367454783478855 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) - ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat))) = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1279981062790787133111560507660597321179635593271602273878956724582631106392560242433838233000300025709440680672776367454783478855 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (44407796278631638839030996923820675969521803562907705578410349222573306242306648377531443355369209735304584277201771566162109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (5029057005133058510646123657600637956235745483961578645097379290742586113827282259742977024016355083866615927781337218461499498714207902651704549117624435 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) + ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat))) = N3.frac (5029057005133058510646123657600637956235745483961578645097379290742586113827282259742977024016355083866615927781337218461499498714207902651704549117624435) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13184550271 : Int) * 549755813888 - (6592275135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082F02AtanUp - q11EdgeS000G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((5029057005133058510646123657600637956235745483961578645097379290742586113827282259742977024016355083866615927781337218461499498714207902651704549117624435 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) + ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F02AtanUp - q11EdgeS000G033082F02AtanDown)) = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082F02AtanSeries.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fb0b1f87588b0e2
  have hBridge52 : q11EdgeS000G033082F02AtanSeries.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68bdbad8bc503136
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) - ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat))) = q11EdgeS000G033082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanH0) + ((q11EdgeS000G033082F02AtanDown * q11EdgeS000G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G033082F02AtanUp - q11EdgeS000G033082F02AtanDown)) = q11EdgeS000G033082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_28b71b833700f68d : q11EdgeS000G033082F02AtanShifted.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c453dc80d297327 : q11EdgeS000G033082F02AtanShifted.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanShifted_exact : atanS q11EdgeS000G033082F02AtanReduced = q11EdgeS000G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082F02AtanReduced q11EdgeS000G033082F02AtanRatio q11EdgeS000G033082F02AtanIndex q11EdgeS000G033082F02AtanSeries q11EdgeS000G033082F02AtanShifted
    q11EdgeS000G033082F02AtanIndex_exact q11EdgeS000G033082F02AtanRatio_exact q11EdgeS000G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02AtanSeries.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fb0b1f87588b0e2
  have hBridge5 : q11EdgeS000G033082F02AtanSeries.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68bdbad8bc503136
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082F02AtanSeries.lo) = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082F02AtanSeries.hi) = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082F02AtanShifted.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b71b833700f68d
  have hBridge17 : q11EdgeS000G033082F02AtanShifted.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c453dc80d297327
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082F02AtanSeries.lo) = q11EdgeS000G033082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082F02AtanSeries.hi) = q11EdgeS000G033082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5949deb32a65ea90 : q11EdgeS000G033082F02AtanPositive.lo = N3.frac (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d5c120618667110 : q11EdgeS000G033082F02AtanPositive.hi = N3.frac (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082F02AtanPositive_exact : atanP q11EdgeS000G033082F02AtanMagnitude = q11EdgeS000G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082F02AtanMagnitude q11EdgeS000G033082F02AtanReduced q11EdgeS000G033082F02AtanShifted q11EdgeS000G033082F02AtanPositive
    q11EdgeS000G033082F02AtanReduced_exact q11EdgeS000G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02AtanMagnitude = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (6134939999190789038861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6061374224365789038860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082F02AtanShifted.lo = N3.frac (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b71b833700f68d
  have hBridge24 : q11EdgeS000G033082F02AtanShifted.hi = N3.frac (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c453dc80d297327
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (5029057005514512404550702298178394160706321591390087768731123934542636909308849289840460591611621979516830217714319000450333486692521308859586333003317363 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F02AtanShifted.hi) = N3.frac (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (5029057005133058510646116818800011046963364273188052376713279984384837426040623184549196747727193768642765787939060491603200261808229213578883360152780685 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F02AtanShifted.lo) = N3.frac (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082F02AtanPositive.lo = N3.frac (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5949deb32a65ea90
  have hBridge46 : q11EdgeS000G033082F02AtanPositive.hi = N3.frac (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d5c120618667110
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082F02AtanShifted.hi) = q11EdgeS000G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082F02AtanShifted.lo) = q11EdgeS000G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082F02AtanValue_exact : atanI q11EdgeS000G033082F02AtanArgument = q11EdgeS000G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082F02AtanArgument q11EdgeS000G033082F02AtanMagnitude q11EdgeS000G033082F02AtanPositive q11EdgeS000G033082F02AtanValue
    q11EdgeS000G033082F02AtanMagnitude_exact q11EdgeS000G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02AtanArgument = N3.frac (6134939999190789038861) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (6134939999190789038861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6134939999190789038861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082F02AtanPositive.lo = N3.frac (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5949deb32a65ea90
  have hBridge10 : q11EdgeS000G033082F02AtanPositive.hi = N3.frac (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d5c120618667110
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1713924907792 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6034273425098589905226355195200084407819487978555971747266878977199812135842043924508973775498533667611382074167428706236957256613518850649718343972531749133473697234944 rfl
  have hInt13 : (62349637025581535788982430013549979077737362183931800088889780682641201647520107475484625257774634511364171722158024270428187876568462844896128851885218826227528672233469 : Int) * 1099511627776 < ((1713924907792 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33964066400390155357019773790693796834476150303781770614461327315088150879307849012968484261833376260465248428904930071597838566170066091322716423080268250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G033082F02AtanPositive.lo) = N3.frac (1713924907792) 1099511627776 := root129_rdn_cert (1713924907792 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1713924907794 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6034273644992505654750661787219970850800783553843054707795506655381648303512697874121053964304752500804610493416982216521223088580865474256641878576903023354471207927807 rfl
  have hInt17 : (62349637025617914067333417489748267751266816144882429181382257480749763021231007008503535761087042855415006624132027656742987878685979570357330320933155522871900123412483 : Int) * 1099511627776 ≤ (1713924907794 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33964066180496239607495467198673910391494854728494687653932699636906314711637195063356404073027157427272020009655376561313572734202719467715792888475896976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G033082F02AtanPositive.hi) = N3.frac (1713924907794) 1099511627776 := root129_rup_cert (1713924907794 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082F02AtanValue.lo = N3.frac (107120306737) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G033082F02AtanValue.hi = N3.frac (856962453897) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713924907792 : Int) * 68719476736 = (107120306737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082F02AtanPositive.lo) = q11EdgeS000G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713924907794 : Int) * 549755813888 = (856962453897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082F02AtanPositive.hi) = q11EdgeS000G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082F02 : EV := ⟨⟨((1641997431399 : Rat) / 549755813888), ((3283994862907 : Rat) / 1099511627776)⟩, ⟨((1748518567921 : Rat) / 1099511627776), ((1748518567943 : Rat) / 1099511627776)⟩, ⟨((107120306737 : Rat) / 68719476736), ((856962453897 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G033082F02AtU_exact : edge q11EdgeS000G033082F02U q11EdgeS000G033082Y = q11EdgeS000G033082F02 := by
  refine q11Edge082_exact q11EdgeS000G033082F02U q11EdgeS000G033082Y q11EdgeS000G033082F02LogArgument q11EdgeS000G033082F02AtanArgument q11EdgeS000G033082F02LogValue q11EdgeS000G033082F02AtanValue q11EdgeS000G033082F02
    q11EdgeS000G033082F02LogArgument_exact q11EdgeS000G033082F02AtanArgument_exact q11EdgeS000G033082F02LogValue_exact q11EdgeS000G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082F02U = N3.frac (6134939999190789038861) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (6134939999190789038861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6134939999190789038861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082F02LogValue.lo = N3.frac (1748518567921) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082F02LogValue.hi = N3.frac (1748518567943) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748518567921 : Int) * (1099511627776 : Int) = (1748518567921 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) = N3.frac (1748518567921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748518567943 : Int) * (1099511627776 : Int) = (1748518567943 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) = N3.frac (1748518567943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082F02AtanValue.lo = N3.frac (107120306737) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G033082F02AtanValue.hi = N3.frac (856962453897) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748518567921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649006940145 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (649006940145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6134939999190789038861 : Int) * (649006940145 : Int) * (275059458707396763886618148864000 : Int) = (796323727369596554035876621194969 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (796323727369596554035876621194969) (275059458707396763886618148864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (107120306737 : Int) * (268612752643942152233025536 : Int) = (24626213639372101550078125 : Int) * 250165120366906889 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.lo) = N3.frac (24626213639372101550078125) (268612752643942152233025536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268612752643942152233025536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275059458707396763886618148864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((796323727369596554035876621194969 : Int) * 268612752643942152233025536 + (24626213639372101550078125 : Int) * 275059458707396763886618148864000) * (275059458707396763886618148864000 : Int) = (821540970136313586023156621194969 : Int) * 275059458707396763886618148864000 * 268612752643942152233025536 := rfl
  have hBridge57 : ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.lo)) = N3.frac (821540970136313586023156621194969) (275059458707396763886618148864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748518567943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649006940167 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (649006940167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6134939999190789038861 : Int) * (649006940167 : Int) * (1375297293536983819433090744320000 : Int) = (3981618636982951450161580464829787 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (3981618636982951450161580464829787) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (856962453897 : Int) * (2148902021151537217864204288 : Int) = (197009709115206705446953125 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.hi) = N3.frac (197009709115206705446953125) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3981618636982951450161580464829787 : Int) * 2148902021151537217864204288 + (197009709115206705446953125 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (4107704850816683741647630464829787 : Int) * 1375297293536983819433090744320000 * 2148902021151537217864204288 := rfl
  have hBridge77 : ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.hi)) = N3.frac (4107704850816683741647630464829787) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275059458707396763886618148864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3283994862798 : Int) * 275059458707396763886618148864000 ≤ (821540970136313586023156621194969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162773528720969993024167890386944 rfl
  have hInt80 : (821540970136313586023156621194969 : Int) * 1099511627776 < ((3283994862798 : Int)+1) * 275059458707396763886618148864000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112285929986426770862450258477055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.lo))) = N3.frac (3283994862798) 1099511627776 := root129_rdn_cert (3283994862798 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3283994862907 : Int)-1) * 1375297293536983819433090744320000 < (4107704850816683741647630464829787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843165817267319065310724947443711 rfl
  have hInt84 : (4107704850816683741647630464829787 : Int) * 1099511627776 ≤ (3283994862907 : Int) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532131476269664754122365796876288 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.hi))) = N3.frac (3283994862907) 1099511627776 := root129_rup_cert (3283994862907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082F02.g.lo = N3.frac (1641997431399) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3283994862798 : Int) * 549755813888 = (1641997431399 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.lo))) = q11EdgeS000G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082F02.g.hi = N3.frac (3283994862907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3283994862907 : Int) * 1099511627776 = (3283994862907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082F02AtanValue.hi))) = q11EdgeS000G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082F02.l.lo = N3.frac (1748518567921) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748518567921 : Int) * 1099511627776 = (1748518567921 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.lo) = q11EdgeS000G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082F02.l.hi = N3.frac (1748518567943) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748518567943 : Int) * 1099511627776 = (1748518567943 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082F02LogValue.hi) = q11EdgeS000G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082F02.a.lo = N3.frac (107120306737) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107120306737 : Int) * 68719476736 = (107120306737 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G033082F02AtanValue.lo = q11EdgeS000G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082F02.a.hi = N3.frac (856962453897) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856962453897 : Int) * 549755813888 = (856962453897 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G033082F02AtanValue.hi = q11EdgeS000G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082F02_exact : edge (q11EdgeS000G033082X + frequencyEdge 2) q11EdgeS000G033082Y = q11EdgeS000G033082F02 := by
  rw [q11EdgeS000G033082F02U_exact]
  exact q11EdgeS000G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
